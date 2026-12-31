module

public import OAI.NumberTheory.Langlands.Calibration.Overlap
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformationAPI.DeformAPI
import all OAI.NumberTheory.Langlands.Calibration.Cone
import OAI.NumberTheory.Langlands.TriSum
import OAI.NumberTheory.Langlands.AFBasic

/-!
# One swing

Take the cone probe of the span switched via overlap alignment.
On basic objects (and their shifts) this indeed gives the prescribed
reading plus its tail reading, despite possible incoherence on
suspensions.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Calibration.Swing

open scoped Ac
open _root_.CategoryTheory Limits ActionA Law LatticeModifications.Lifting Wk

variable {C : TriCat.{0}} {A D : Ac.{0}} [Tensor A]
  {S : ActionA C.ac A} {T : ActionA D A} {F G : ModFun S T}
  {U V : ℕ → C → Prop} {k N : ℕ} {l r : C → ℝ}

private abbrev endo (X : Calibration.End S) : Wk S S :=
  ⟨X.exact.af, X.move.app, X.move.natural⟩

private def edge {X Y : Calibration.End S} (e : Edge X Y) : Mor (endo X) (endo Y) :=
  Wk.mk (fun z => C.packMor (e.arrow.app (C.unpack z)))
    (fun f => congrArg C.packMor (e.arrow.naturality f.untri))
    (fun z a => congrArg C.packMor (e.comm (C.unpack z) a))

private abbrev atEnd (F : ModFun S T) (X : Calibration.End S) : Wk S T :=
  post (ofMod F) (endo X)

variable {p : C.ac → Prop}

private def cross (i : Aligned F G p) (J : Calibration.End S)
    (j : ∀ x, p (J.exact.af x)) : Mor (atEnd F J) (atEnd G J) :=
  Wk.mk (fun x => (i.eta _ (j x)).hom)
    (fun f => i.natural _ _ (J.exact.af.map f))
    (fun x a => (i.move (j x) (j _) a (J.move.app x a).hom).trans (Mor.seq_assoc ..).symm)

private def bridge (i : Aligned F G p) (d : Sway S) (j : ∀ x, p (d.J.exact.af x)) :
    Mor (atEnd F d.J) (bip (atEnd F d.L) (atEnd G d.R)) :=
  bip.lift ((post (ofMod F)).map (edge d.left))
    (cross i _ j ≫ₐ (post (ofMod G)).map (edge d.right))

variable [Abel D] [Measured D]

private def Small (F : AF C.ac D) : Prop :=
  F.Cohom ∧ Bounded (fun X => len D (F.sample X))

private lemma small (h : FitsModel F.toAF l) (b : Bounded l) (J : Calibration.End S) :
    Small (af (atEnd F J)) := by
  refine ⟨fun _ _ _ _ _ t => h.1 (J.exact t), fun X => ?_⟩
  refine (b (J.func.obj X)).subset ?_
  intro n hn hz
  obtain ⟨e⟩ := J.exact.shift X n
  exact hn (((len D).iso (F.toAF.sampleIso e)).trans ((h.2 _).trans hz))

private lemma small_bip {L R : Wk S T} (h : Small (af L)) (k : Small (af R)) :
    Small (af (bip L R)) := by
  refine ⟨fun _ _ _ _ _ t => bip.exact_map (h.1 t) (k.1 t), fun X => ?_⟩
  have e (Y) : len D ((af (bip L R)).sample Y) =
      len D ((af L).sample Y) + len D ((af R).sample Y) :=
    (len D).bip _ _
  simp only [e]
  exact finite_add (h.2 X) (k.2 X)

/-- The cone lemma with Wk as input (same construction as `probe_cone`). -/
private theorem coned [Abel A] [Measured A] [TensorMeasured A]
    [EnvelopeAPI] [DeformationAPI] {L R : Wk S T}
    (join : JoinPrinciple A) (s : ActionShift S) (real : T.IsRealizable)
    (e : Mor L R) (hf : Small (af L)) (hg : Small (af R)) :
    ∃ w, Probe S w ∧
      ∀ X, w X = (len D).sb (app e (s.shift (C.pack X))).ker +
        len D (app e (C.pack X)).range.quot := by
  have flat : Flat T := fun a => (real.measured.right_scales a).exact
  let K := (Ker.std e).obj flat
  let i : Mor K L := (Ker.std e).incl flat
  let Q := (Coker.std e).obj flat
  let p : Mor R Q := (Coker.std e).proj flat

  let z : Zig C D :=
    ⟨af L, af R, hf.1, hg.1, e.1, af K, af Q, i.1, p.1,
      fun X => (app e X).ker.incl_monic, fun X => (app e X).range.proj_epic,
      fun X => (app e X).exact_ker, fun X => (app e X).exact_range⟩
  let shift : Wk S S := ⟨s.shift, s.move.app, s.move.natural⟩
  have res := z.respects (mv L) (mv R) (mv K) (mv Q)
    (over e) (over i) (over p) flat s (mv (Wk.seq shift K)) (fun _ _ => rfl)
  obtain ⟨N, compat, rank⟩ := DeformationAPI.deform join real res
  let w (X : C) :=
    len D ((s.shift.seq z.K).sample X) + len D (z.Q.sample X)
  have c := z.cone s.toTriShift (w := w) (fun _ => rfl) (fun _ => rfl)
    hf.2 hg.2 (fun _ => rfl)
  have mass (X : C) : N.mass (C.pack X) = w X :=
    (rank _).trans (Differential.rank_aid ..)
  refine ⟨w, ⟨fun X => (c X).1, N, compat, ?_, mass⟩, fun _ => rfl⟩
  intro _ _ _ _ _ t
  rw [rank, rank, mass]
  exact z.rank_add _ t

private structure Same {X Y X' Y' : D} (f : Mor X Y) (g : Mor X' Y') : Prop where
  rk : (len D).rk f = (len D).rk g
  src : len D X = len D X'
  tgt : len D Y = len D Y'

private lemma compare (H : AF C.ac D) {x y z} (f : Mor x y) (g : Mor x z)
    {x' y' z' : D} {a : Mor x' y'} {b : Mor x' z'}
    (i : IsoA (H x) x') (j : IsoA (H y) y') (k : IsoA (H z) z')
    (p : H.map f ≫ₐ j.hom = i.hom ≫ₐ a) (q : H.map g ≫ₐ k.hom = i.hom ≫ₐ b) :
    Same (bip.lift a b) (H.map (bip.lift f g)) := by
  let e := (H.bipIso y z).trans (bip.iso j k)
  refine ⟨?_, (len D).iso i.symm, (len D).iso e.symm⟩
  have eq : H.map (bip.lift f g) ≫ₐ e.hom = i.hom ≫ₐ bip.lift a b := by
    change _ ≫ₐ (H.bipIso _ _).hom ≫ₐ bip.map j.hom k.hom = _
    rw [← Mor.seq_assoc, H.bipIso_lift]
    apply bip.ext_in <;> simp [p,q]
  rw [← (len D).rk_epic_seq i.hom_isIso.epic, ← eq]
  exact (len D).rk_seq_monic _ e.hom_isIso.monic

private def span (d : Sway S) (X : C) :=
  bip.lift (C.packMor (d.left.arrow.app X)) (C.packMor (d.right.arrow.app X))

private lemma row (d : Sway S) (X : C) :
    ∃ g : d.L.func.obj X ⊞ d.R.func.obj X ⟶ X ⊞ d.tail X, C.tri (span d X).untri g := by
  have e : span d X = C.packMor (biprod.lift (d.left.arrow.app X) (d.right.arrow.app X)) := by
    unfold span
    apply bip.ext_in
    · rw [bip.lift_fst]
      exact (congrArg C.packMor (biprod.lift_fst ..)).symm
    · rw [bip.lift_snd]
      exact (congrArg C.packMor (biprod.lift_snd ..)).symm
  rw [e]
  exact d.triangle X

variable (i : Aligned F G p) (d : Sway S) (j : ∀ x, p (d.J.exact.af x))

private lemma sameLeft (X : C.ac) (h : p (d.R.exact.af X)) :
    Same (app (bridge i d j) X) (F.map (span d (C.unpack X))) :=
  compare F.toAF (app (edge d.left) X) (app (edge d.right) X)
    (a := F.map (app (edge d.left) X))
    (b := (i.eta _ (j X)).hom ≫ₐ G.map (app (edge d.right) X))
    (.refl _) (.refl _) (i.eta _ h) (by simp) (by simp; exact i.natural ..)

private lemma sameRight (X : C.ac) (h : p (d.L.exact.af X)) :
    Same (app (bridge i d j) X) (G.map (span d (C.unpack X))) :=
  compare G.toAF (app (edge d.left) X) (app (edge d.right) X)
    (a := F.map (app (edge d.left) X))
    (b := (i.eta _ (j X)).hom ≫ₐ G.map (app (edge d.right) X))
    (i.eta _ (j X)).symm (i.eta _ h).symm (.refl _)
    (by
      apply (i.eta _ (j X)).hom_isIso.cancel_left.mp
      simp only [IsoA.symm_hom]
      rw [← Mor.seq_assoc, ← i.natural (j X) h]
      simp)
    (by simp)

private lemma susp {x y x' y' : C} (a : C.susp x x') (b : C.susp y y') :
    C.susp (x ⊞ y) (x' ⊞ y') := by
  apply (a.ext.biprod b.ext).susp
  rw [IsZero.iff_id_eq_zero]
  apply biprod.hom_ext
  · exact (isZero_zero _).eq_of_tgt _ _
  · exact (isZero_zero _).eq_of_tgt _ _

private lemma rhythm (r : Rhythm l) (b : Bounded l) {X Y : C} (a : C.susp X Y) :
    (l (d.J.func.obj Y) - r.rk (span d Y).untri) +
      (l (d.L.func.obj X ⊞ d.R.func.obj X) - r.rk (span d X).untri) =
    l (X ⊞ d.tail X) := by
  obtain ⟨_, t⟩ := row d X
  obtain ⟨_, u⟩ := row d Y
  obtain ⟨_, v⟩ := t.rot (a.map d.J.exact)
  obtain ⟨_, w⟩ := v.rot (susp (a.map d.L.exact) (a.map d.R.exact))
  obtain ⟨_, z⟩ := w.rot (susp a (d.susp a))
  rw [r.unique r b (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) u z]
  erw [← r.cohom w, ← r.cohom t, ← r.cohom v]
  erw [add_sub_cancel_right, add_sub_cancel_left, add_comm]

private lemma read {H : AF C.ac D} (fit : FitsModel H l) (b : Bounded l)
    {X Y : C} (a : C.susp X Y) {x y x' y' : D} {f : Mor x x'} {g : Mor y y'}
    (m : Same f (H.map (span d X))) (n : Same g (H.map (span d Y))) :
    (len D).sb g.ker + len D f.range.quot = l X + l (d.tail X) := by
  have add : l (X ⊞ d.tail X) = l X + l (d.tail X) := by
    rw [← fit.2, ← fit.2, ← fit.2]
    exact ((len D).iso (H.bipIso (C.pack X) (C.pack _))).trans ((len D).bip ..)
  rw [← add, ← rhythm d fit.rhythm b a, ← fit.2, ← fit.2]
  congr 1
  · rw [eq_sub_iff_add_eq]
    exact ((congrArg ((len D).sb g.ker + ·) n.rk.symm).trans ((len D).ker_add_rk g)).trans n.src
  · rw [eq_sub_iff_add_eq, add_comm]
    exact ((congrArg (· + len D f.range.quot) m.rk.symm).trans
      ((len D).sb_add_quot f.range)).trans m.tgt

variable [Abel A] [Measured A] [TensorMeasured A] [AllLengths A]
  [EnvelopeAPI] [DeformationAPI]

public theorem probe (join : JoinPrinciple A) (reg : Regular S)
    (meets : d.Meets U V k) (le : 2 * (k+1) ≤ N) (u : IsSupport U) (v : IsSupport V)
    (pl : Probe S l) (pr : Probe S r)
    (agree : ∀ X, U N X ∧ V N X → l X = r X) :
    ∃ w, Probe S w ∧ (∀ X, U 1 X → w X = l X + l (d.tail X)) ∧
      (∀ X, V 1 X → w X = r X + r (d.tail X)) := by
  obtain ⟨D, _, _, T, F, G, real, f, g, ⟨i⟩⟩ := overlap join reg u v le pl pr agree
  let p (x : C.ac) := U (k+1) (C.unpack x) ∧ V (k+1) (C.unpack x)
  change Aligned F G p at i
  have up := u.mono (Nat.le_succ k)
  have vp := v.mono (Nat.le_succ k)
  have j (x) : p (d.J.exact.af x) :=
    ⟨up _ (meets.joint (C.unpack x)).1, vp _ (meets.joint (C.unpack x)).2⟩
  have left (X : C) (x : U 1 X) : p (C.pack (d.R.func.obj X)) := by
    obtain ⟨_, t⟩ := row d X
    have y := u.ext t.ext (meets.joint X).1 (u.sum x (meets.tail_left x))
    exact ⟨u.retract _ _ biprod.inr_snd y, vp _ (meets.right X)⟩
  have right (X : C) (x : V 1 X) : p (C.pack (d.L.func.obj X)) := by
    obtain ⟨_, t⟩ := row d X
    have y := v.ext t.ext (meets.joint X).2 (v.sum x (meets.tail_right x))
    exact ⟨up _ (meets.left X), v.retract _ _ biprod.inl_fst y⟩
  obtain ⟨s⟩ := reg.shift
  obtain ⟨w, pw, e⟩ := coned join s real (bridge i d j) (small f pl.bounded _)
    (small_bip (small f pl.bounded _) (small g pr.bounded _))
  refine ⟨w, pw, fun X x => (e X).trans ?_, fun X x => (e X).trans ?_⟩
  · exact read d f pl.bounded (s.susp X) (sameLeft i d j (C.pack X) (left X x))
      (sameLeft i d j _ (left _ ((u.susp (s.susp X)).mp x)))
  · exact read d g pr.bounded (s.susp X) (sameRight i d j (C.pack X) (right X x))
      (sameRight i d j _ (right _ ((v.susp (s.susp X)).mp x)))

end OAI.NumberTheory.Langlands.Calibration.Swing
