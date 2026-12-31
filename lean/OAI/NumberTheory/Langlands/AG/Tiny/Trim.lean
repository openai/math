module

public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI
public import OAI.NumberTheory.Langlands.AG.API

public import OAI.NumberTheory.Langlands.AG.Affine

import OAI.NumberTheory.Langlands.AG.FpqcDesc
import OAI.NumberTheory.Langlands.AG.QC.PullComm
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.QcqsMap

/-! # Descending sections, along decreasing sequences of closed subspaces -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tiny

open Space QC

variable {k : Type} [Field k] {X Y : Space k}

/-- Decreasing sequence of closed subspaces, and intersection. -/
structure Trim (X : Space k) where
  cut : ℕ → Subsp X
  edge : Subsp X
  anti : Antitone cut
  mem : ∀ {A} (x : X A), edge.mem x ↔ ∀ n, (cut n).mem x
  closed : ∀ n, ClosedImm (cut n).ι

namespace Trim

variable (D : Trim X)

abbrev face {n m} (h : n ≤ m) : (D.cut m).space ⟶ (D.cut n).space :=
  Subsp.restrict _ _ (𝟙 X) fun e => D.anti h e

abbrev proj (n : ℕ) : D.edge.space ⟶ (D.cut n).space :=
  Subsp.restrict _ _ (𝟙 X) fun e => (D.mem _).mp e n

def system : InvSystem k ℕ where
  obj n := (D.cut n).space
  map h := D.face h
  map_refl _ := rfl
  map_trans _ _ := rfl

lemma isLimit : D.system.IsLimit D.proj where
  comm _ := rfl
  lift x h := by
    have k (n) : (x 0).1 = (x n).1 := congrArg Subtype.val (h (Nat.zero_le n)).symm
    exact ⟨⟨(x 0).1, (D.mem _).mpr fun n => by rw [k n]; exact (x n).2⟩,
      fun n => Subtype.ext (k n)⟩
  uniq x y e := Subtype.ext (congrArg (D.cut 0).ι.app (e 0))

lemma closed_face {n m} (h : n ≤ m) : ClosedImm (D.face h) :=
  .of_comp (D.closed m) (D.closed n).affine.separated

lemma isAffineLimit [QcSepScheme X] : D.system.IsAffineLimit D.proj where
  toIsLimit := D.isLimit
  stage n := by
    have := (D.closed n).affine.qcSepScheme
    exact inferInstanceAs (QcqsScheme (D.cut n).space)
  transition h := (D.closed_face h).affine

def pre (a : Y ⟶ X) : Trim Y where
  cut n := (D.cut n).preimage a
  edge := D.edge.preimage a
  anti := fun _ _ h _ _ e => D.anti h e
  mem _ := D.mem _
  closed n := (D.closed n).base ((D.cut n).isPullback_preimage a).flip

variable [AffineLimitLaw] [ChartedAPI k]

omit [AffineLimitLaw] in
private lemma atlas (hx : Charted X) :
    ∃ (U : Space k) (a : U ⟶ X),
      QcSepScheme U ∧ QcSepScheme (pb a a) ∧ FpqcSurj a := by
  obtain ⟨U, a, ha, hs⟩ := hx.atlas
  refine ⟨_, _, ha.domain.qcSepScheme, (ha.domain.pb ha.domain hx a a).qcSepScheme, ?_⟩
  have e := ha.etale.smooth
  have h : FpqcJoint (fun _ : Unit => a) :=
    .of_flat_lfp (fun _ => e.flat) (fun _ => e.locallyFinitePresentation) fun y => ⟨(), hs y⟩
  exact fun _ y => (h y).mono fun _ h => h.choose_spec

lemma eq_hom (hx : Charted X) (n : ℕ) {M N : QC (D.cut n).space} (hm : M.IsBundle)
    {u v : M ⟶ N} (e : (pull (D.proj n)).map u = (pull (D.proj n)).map v) :
    ∃ m, ∃ h : n ≤ m, (pull (D.face h)).map u = (pull (D.face h)).map v := by
  obtain ⟨U, a, _, _, ha⟩ := atlas hx
  obtain ⟨m, h, he⟩ := (D.pre a).isAffineLimit.law.eq_hom
    (hm.pull ((D.cut n).preimageMap a))
    (f := (pull ((D.cut n).preimageMap a)).map u)
    (g := (pull ((D.cut n).preimageMap a)).map v)
    (congrArg (pull (D.edge.preimageMap a)).map e)
  exact ⟨_, h, (ha.base ((D.cut m).isPullback_preimage a)).joint.qc_ext fun _ => he⟩

lemma lift_hom (hx : Charted X) {M N : QC X} (hm : M.IsBundle)
    (u : (pull D.edge.ι).obj M ⟶ (pull D.edge.ι).obj N) :
    ∃ n, ∃ v : (pull (D.cut n).ι).obj M ⟶ (pull (D.cut n).ι).obj N,
      (pull (D.proj n)).map v = u := by
  obtain ⟨U, a, _, _, ha⟩ := atlas hx
  let U' := D.pre a
  obtain ⟨n, _, v, hv⟩ := U'.isAffineLimit.law.lift_hom
    ((hm.pull a).pull (U'.cut 0).ι)
    (N := (pull ((U'.cut 0).ι ≫ a)).obj N)
    ((pull (D.edge.preimageMap a)).map u)
  change (pull (U'.proj n)).map v = (pull (D.edge.preimageMap a)).map u at hv
  change (pull ((U'.cut n).ι ≫ a)).obj M ⟶ (pull ((U'.cut n).ι ≫ a)).obj N at v
  -- Make v agree on overlaps
  let b := pb.fst a a
  let c := pb.snd a a
  let e : b ≫ a = c ≫ a := pb.condition a a
  let T := U'.pre b
  let s := (T.cut n).ι
  let b' := (U'.cut n).preimageMap b
  let c' : (T.cut n).space ⟶ (U'.cut n).space :=
    (T.cut n).restrict _ c fun {_ x} h =>
      (congrArg ((D.cut n).mem) x.2).mp h
  let w (Q : QC X) := (pull s).map ((pullCongr e).hom.app Q)
  let v₁ := (pull b').map v ≫ w N
  let v₂ := w M ≫ (pull c').map v

  have H {A} (x y : U'.edge.space A) (d : a.app x.1 = a.app y.1) (m) :
      N.move d (v.app ((U'.proj n).app x) m) =
        v.app ((U'.proj n).app y) (M.move d m) := by
    change N.move d (((pull (U'.proj n)).map v).app x m) =
      ((pull (U'.proj n)).map v).app y _
    erw [hv]
    have t : (D.edge.preimageMap a).app x = (D.edge.preimageMap a).app y := Subtype.ext d
    have r := (u.app_move t m).symm
    erw [pull_move, pull_move] at r
    exact r
  have W {A} (x : (T.cut n).space A) (m) :
      v₁.app x m = v₂.app x m ↔
      N.move x.1.2 (v.app (b'.app x) m) =
        v.app (c'.app x) (M.move x.1.2 m) := by
    change (((pullCongr e).hom.app N).app x.1 (v.app (b'.app x) m) =
      v.app (c'.app x) (((pullCongr e).hom.app M).app x.1 m)) ↔ _
    erw [pullCongr_hom_app, pullCongr_hom_app]
    rfl
  obtain ⟨l, h, d⟩ := T.isAffineLimit.law.eq_hom
    ((hm.pull (b ≫ a)).pull s) (f := v₁) (g := v₂) (by
      ext A x m
      refine (W ((T.proj n).app x) _).mpr ?_
      have k := congrArg (·.app x.1) e
      exact H ⟨_, x.2⟩ ⟨_, (congrArg D.edge.mem k).mp x.2⟩ k m)
  let z := (pull (U'.face h)).map v
  obtain ⟨g, hg⟩ := (ha.base ((D.cut l).isPullback_preimage a)).joint.exists_qc_hom
    (M := (pull (D.cut l).ι).obj M) (N := (pull (D.cut l).ι).obj N)
    (fun _ => z) (by
      intro _ _ A x y e m
      erw [pull_move, pull_move]
      let t : (T.cut l).space A := ⟨⟨(x.1, y.1), congrArg Subtype.val e⟩, x.2⟩
      exact (W ((T.face h).app t) m).mp (congrArg (fun f => f.app t m) d))
  exact ⟨_, g, (ha.base (D.edge.isPullback_preimage a)).joint.qc_ext fun _ =>
    (congrArg (pull (U'.proj l)).map (hg ())).trans hv⟩

lemma lift_sec (hx : Charted X) {M : QC X}
    (s : ((pull D.edge.ι).obj M).Sec) :
    ∃ n, ∃ t : ((pull (D.cut n).ι).obj M).Sec, t.pull (D.proj n) = s := by
  obtain ⟨n, f, h⟩ := D.lift_hom hx (unit_isLine X).isBundle (N := M) s.hom
  exact ⟨n, .ofHom f, (congrArg Sec.ofHom h).trans s.ofHom_hom⟩

lemma eq_sec (hx : Charted X) (n : ℕ) {M : QC (D.cut n).space}
    {s t : M.Sec} (e : s.pull (D.proj n) = t.pull (D.proj n)) :
    ∃ m, ∃ h : n ≤ m, s.pull (D.face h) = t.pull (D.face h) := by
  obtain ⟨m, h, w⟩ := D.eq_hom hx n (unit_isLine _).isBundle (u := s.hom) (v := t.hom)
    (congrArg Sec.hom e)
  refine ⟨m, h, ?_⟩
  rw [← (s.pull _).ofHom_hom, ← (t.pull _).ofHom_hom]
  exact congrArg Sec.ofHom w

end Trim
end OAI.NumberTheory.Langlands.AG.Tiny
