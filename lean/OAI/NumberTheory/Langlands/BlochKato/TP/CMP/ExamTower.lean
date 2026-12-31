module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Puissance
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Flat
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Exam

/-!
# Towers for the degree-one comparison

`Ink`: matrix-valued action and lens data on standard lattices, hence
finite exams at each precision. `Operates.examTower` packages the
tower; `examTower_budget` is key for the slope. `inspect` identifies
its rationalization with pairs of rational parameter and rational
parts on the vertices satisfying the equations. We also have a tiled
criterion here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Function Tower

structure Ink (p : ℕ) [Fact p.Prime] (ι κ : Type) where
  ρ : AbsGal ℚ → Matrix ι ι ℤ_[p]
  lens : AbsGal ℚ → AbsGal ℚ → Matrix ι κ ℤ_[p]

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Ink
variable (i : Ink p ι κ)

def a (n : ℕ) : Dye (digits p n ι) := fun g => digits.mat n (i.ρ g)

def l (n : ℕ) : Lens (digits p n κ) (digits p n ι) := fun g k =>
  digits.mat n (i.lens g k)

structure Good (S : Finset VPlace) (v : VPlace) : Prop where
  a (n : ℕ) : (i.a n).Good S
  l (n : ℕ) : (i.l n).Good (i.a n) v

omit [Fintype κ] in
lemma a_maps {m n : ℕ} (h : m ≤ n) :
    (i.a n).Maps (i.a m) (digits.down p ι h) :=
  fun _ _ => digits.down_mat _ h _

lemma l_maps {m n : ℕ} (h : m ≤ n) :
    (i.l n).Maps (i.l m) (digits.down p κ h) (digits.down p ι h) :=
  fun _ _ _ => (digits.down_mat _ h _).symm

variable {S : Finset VPlace} {v : VPlace}

lemma Good.mk' [DecidableEq ι]
    (hρ : Continuous i.ρ) (one : i.ρ 1 = 1) (mul : ∀ g h, i.ρ (g*h) = i.ρ g * i.ρ h)
    (unram : ∀ q : FinPlace ℚ, q.toPlace ∉ S →
      ∀ τ ∈ AbsGal.inertia q.Comp, i.ρ (q.loc.galMap τ) = 1)
    (hl : Continuous (uncurry i.lens))
    (equiv : ∀ g h (k : AbsGal v.Comp),
      i.lens (g * v.loc.galMap k) (h * v.loc.galMap k) =
        i.ρ (v.loc.galMap k)⁻¹ * i.lens g h)
    (cocycle : ∀ g h k, i.lens g k = i.lens g h + i.lens h k) :
    i.Good S v where
  a n := {
    locallyConstant := (digits.locallyConstant_mat n).comp_continuous hρ
    one _ := by rw [Ink.a, one, digits.mat_one]
    mul g h x := by simp only [Ink.a, mul]; exact digits.mat_mul _ _ _
    unram q h τ ht _ := by rw [Ink.a, unram q h τ ht, digits.mat_one] }
  l n := {
    locallyConstant := (digits.locallyConstant_mat n).comp_continuous hl
    equiv g h k x := by simp only [Ink.l, Ink.a, equiv]; exact digits.mat_mul _ _ _
    cocycle g h k x := by simp only [Ink.l]; rw [cocycle g h k, digits.mat_add] }

end Ink

variable {R : Type} [Ring R] {W : Nominal R}


namespace Nominal.Exact

variable (p ι)

@[instance_reducible]
def seqTower (e : W.Exact) : Tower R where
  X n := W.val (digits p n ι)
  down h := W.map (digits.down p ι h)
  down_self _ _ := by rw [show digits.down p ι le_rfl = AddMonoidHom.id _ from
    AddMonoidHom.ext (digits.down_self p ι), e.id]
  down_down h k _ := by
    rw [← e.comp]
    exact congrArg (fun f => W.map f _) (AddMonoidHom.ext (digits.down_down p ι h k))

def seqStep (e : W.Exact) : (e.seqTower p ι).Step p where
  u n := W.map (digits.up p ι n 1)
  inj n := e.inj (digits.up_injective p ι n 1)
  exact n := e.exact _ _ (digits.exact p ι n 1)
  u_down n x := by
    change W.map _ (W.map _ x) = _
    have h : (digits.up p ι n 1).comp (digits.down p ι (Nat.le_succ n)) =
        p • AddMonoidHom.id _ := AddMonoidHom.ext fun y => by
      simpa using digits.up_down p ι n 1 y
    rw [← e.comp, h, e.nsmul, e.id]

lemma seqTower_flat (e : W.Exact) : (e.seqTower p ι).Flat p :=
  ⟨⟨e.seqStep p ι⟩, fun _ _ h => e.surj (digits.down_surjective p ι h)⟩

end Nominal.Exact

namespace Album.Operates

variable {B : Album W} (o : B.Operates)

section
variable (p ι)

/-- Principal parts. -/
abbrev parts (S : Finset VPlace) (X : Fan) :=
  (o.pp_exact S X).seqTower p ι

lemma parts_flat (S : Finset VPlace) (X : Fan) :
    (o.parts p ι S X).Flat p := Nominal.Exact.seqTower_flat ..

/-- Laurent entries. -/
abbrev laurent (X : Test) (v : VPlace) :=
  (o.ll_exact v X).seqTower p ι

lemma laurent_flat (X : Test) (v : VPlace) :
    (o.laurent p ι X v).Flat p := Nominal.Exact.seqTower_flat ..

variable (S : Finset VPlace)

def mkHom (X : Fan) :
    pi (fun v : ↥S => o.laurent p ι X.test v) ⟶t o.parts p ι S X where
  f _ := (B.curve _ _).mkP S _
  down_f _ _ := o.mapP_mk ..

def lightHom (X : Fan) (v : ↥S) :
    o.laurent p ι X.test v ⟶t o.parts p ι S X where
  f _ := (B.fil _ _).light S v
  down_f := by
    classical
    intro m n h x
    change B.mapP _ _ _ ((B.curve _ _).mkP S _ (LinearMap.single _ _ v x)) =
      (B.curve _ _).mkP S _ (LinearMap.single _ _ v _)
    rw [o.mapP_mk]
    congr 1
    funext w
    by_cases he : w = v
    · subst w; simp; rfl
    · simp [he]

end


section
variable (p ι κ) (S : Finset VPlace) (J : Finset ℕ)

abbrev vertices := pi (fun i : ↥J => o.parts p ι S (.vertex i))

abbrev paper :=
  (o.exact.seqTower p κ).prod (o.vertices p ι S J)

lemma paper_flat : (o.paper p ι κ S J).Flat p :=
  (o.exact.seqTower_flat p κ).prod (.pi fun _ => o.parts_flat ..)

abbrev Sheets :=
  (o.exact.seqTower p κ).L p × (∀ i : ↥J, (o.parts p ι S (.vertex i)).L p)

def paperEquiv :
    (o.paper p ι κ S J).L p ≃ₗ[R] o.Sheets p ι κ S J :=
  (prodL ..).trans ((LinearEquiv.refl ..).prodCongr (piL ..))

end

variable {I : Ink p ι κ} {S : Finset VPlace} {h : ℝ}

def switchHom {v : VPlace} (hi : I.Good S v)
    {X Y : Test} (k : X ≤ Y) (w : VPlace) :
    o.laurent p ι Y w ⟶t o.laurent p ι X w where
  f n := (B.switch (I.a n) k).loc w
  down_f {m n} h x := congrArg (fun g => Curve.Hom.loc g w x)
    (o.switch_cross (hi.a n).toAction (hi.a m).toAction k (I.a_maps h)).symm


def flashHom {v : VPlace} (hi : I.Good S v) (X : Test)
    (i j : ℕ) (mi : i ∈ X.face) (mj : j ∈ X.face) :
    o.exact.seqTower p κ ⟶t o.laurent p ι X v where
  f n := B.flash (I.a n) v (I.l n) X i j
  down_f {m n} h x := by
    apply o.at_ext
    intro g
    let f (k : ℕ) := (I.a k (g X.root)).comp (I.l k (g i) (g j))
    have he : (digits.down p ι h).comp (f n) = (f m).comp (digits.down p κ h) :=
      AddMonoidHom.ext fun _ => (I.a_maps h ..).trans (congrArg _ (I.l_maps h ..).symm)
    have aux (k) y : B.At g (B.flash (I.a k) v (I.l k) X i j y)
        (B.nomL _ X v (W.map (f k) y)) :=
      o.flash_ok (hi.a k).toAction (hi.l k) X i j mi mj g y
    refine (o.at_map (digits.down p ι h) (aux n x)).trans ?_
    rw [o.map_nomL, ← o.exact.comp, he, o.exact.comp]
    exact (aux ..).symm

variable (hs : Scene S h) (v : ↥S) (hi : I.Good S v)


def sendHom {X Y : Fan} (sh : X.Short h) (k : X ≤ Y) :
    o.parts p ι S Y ⟶t o.parts p ι S X where
  f n := B.send S (I.a n) k
  down_f {m n} d x := by
    obtain ⟨y, rfl⟩ := Curve.mkP_surj x
    change B.mapP _ (digits.down p ι d) X _ = B.send _ _ _ (B.mapP _ _ _ _)
    rw [o.send_mk hs (hi.a n) sh, o.mapP_mk, o.mapP_mk, o.send_mk hs (hi.a m) sh]
    exact congrArg _ (funext fun w =>
      (o.switchHom hi (Fan.test_mono k) w).down_f d (y w))

def signalHom (X : Fan) (i j : ℕ) (mi : i ∈ X.face) (mj : j ∈ X.face) :
    o.exact.seqTower p κ ⟶t o.parts p ι S X :=
  (o.lightHom p ι S X v).comp (o.flashHom hi X.test i j mi mj)

variable (J : Finset ℕ)

section
variable (X : Fan) (sh : X.Short h) (i j : ↥J)
  (ki : X ≤ Fan.vertex i) (kj : X ≤ Fan.vertex j)

def scoreHom :
    o.paper p ι κ S J ⟶t o.parts p ι S X :=
  (o.sendHom hs v hi sh kj).comp ((proj _ j).comp (snd _ _)) -
    (o.sendHom hs v hi sh ki).comp ((proj _ i).comp (snd _ _)) -
    (o.signalHom v hi X i j ((X.le_vertex _).mp ki) ((X.le_vertex _).mp kj)).comp (fst _ _)

lemma scoreHom_f (n) :
    (o.scoreHom hs v hi J X sh i j ki kj).f n =
      B.score S (I.a n) v (I.l n) J X i j ki kj := rfl

def scoreL : o.Sheets p ι κ S J →ₗ[R] (o.parts p ι S X).L p :=
  (o.scoreHom hs v hi J X sh i j ki kj).L p ∘ₗ (o.paperEquiv p ι κ S J).symm

lemma scoreL_apply (x) :
    o.scoreL hs v hi J X sh i j ki kj x =
      (o.sendHom hs v hi sh kj).L p (x.2 j) - (o.sendHom hs v hi sh ki).L p (x.2 i) -
        (o.signalHom v hi X i j ((X.le_vertex _).mp ki) ((X.le_vertex _).mp kj)).L p x.1 := by
  obtain ⟨y, rfl⟩ := (o.paperEquiv p ι κ S J).surjective x
  simp only [scoreL, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    scoreHom, Tower.Hom.sub_L, Tower.Hom.comp_L]
  simp only [paperEquiv, LinearEquiv.trans_apply, prodL_apply,
    LinearEquiv.prodCongr_apply, piL_apply]
  rfl

end

def graded : (o.paper p ι κ S J).Sub where
  space n := B.exam S h (I.a n) v (I.l n) J
  down_mem d x hx := (B.mem_exam ..).mpr fun X sh i j face ki kj => by
    have g := (o.scoreHom hs v hi J X sh i j ki kj).down_f d x
    rw [scoreHom_f, scoreHom_f, (B.mem_exam ..).mp hx X sh i j face ki kj, map_zero] at g
    exact g.symm

abbrev examTower := (o.graded hs v hi J).obj

lemma mem_graded (n) (x) :
    x ∈ (o.graded hs v hi J).space n ↔
      ∀ X (sh : X.Short h) (i j : ↥J), X.face = {i.val, j.val} → ∀ ki kj,
        (o.scoreHom hs v hi J X sh i j ki kj).f n x = 0 :=
  B.mem_exam ..

lemma graded_step_mem (n) (x) :
    (o.paper_flat p ι κ S J).step.u n x ∈ (o.graded hs v hi J).space (n+1) ↔
      x ∈ (o.graded hs v hi J).space n := by
  rw [mem_graded, mem_graded]
  repeat' apply forall_congr'; intro
  rw [Tower.Hom.respects _ (o.paper_flat ..) (o.parts_flat ..)]
  exact map_eq_zero_iff _ ((o.parts_flat ..).step.inj _)


lemma examTower_budget : (o.examTower hs v hi J).Budget p := by
  let s := (o.paper_flat p ι κ S J).step
  refine ⟨{
    u n := (s.u n).restrict (fun x hx => (o.graded_step_mem ..).mpr hx)
    inj n _ _ e := Subtype.ext (s.inj n (congrArg Subtype.val e))
    exact := ?_
    u_down n x := Subtype.ext (s.u_down n x.1)
  }⟩
  intro n x
  constructor
  · intro e
    obtain ⟨y, hy⟩ := (s.exact n x.1).mp (congrArg Subtype.val e)
    exact ⟨⟨y, (o.graded_step_mem ..).mp (hy.symm ▸ x.2)⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact Subtype.ext ((s.exact n).apply_apply_eq_zero y.1)

def inspect :
    (o.examTower hs v hi J).L p →ₗ[R] o.Sheets p ι κ S J :=
  (o.paperEquiv p ι κ S J).toLinearMap ∘ₗ (o.graded hs v hi J).incl.L p

lemma inspect_injective : Injective (o.inspect hs v hi J) :=
  (o.paperEquiv p ι κ S J).injective.comp ((o.graded hs v hi J).L_injective p)

lemma scoreL_inspect (x) (X) (sh) (i j : ↥J)
    (face : X.face = {i.val, j.val}) (ki kj) :
    o.scoreL hs v hi J X sh i j ki kj (o.inspect hs v hi J x) = 0 := by
  obtain ⟨k, y, rfl⟩ := (o.examTower hs v hi J).lim.exists_frac x
  simp only [inspect, scoreL, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, Tower.Hom.L_frac]
  let f := o.scoreHom hs v hi J X sh i j ki kj
  have e : f.lim ((o.graded hs v hi J).incl.lim y) = 0 := by
    refine Tower.ext _ fun n => ?_
    rw [Tower.Hom.π_lim, Tower.Hom.π_lim, map_zero]
    exact (o.mem_graded ..).mp ((o.examTower hs v hi J).π n y).2 X sh i j face ki kj
  rw [e, map_zero]

lemma score_zero_of_scoreL_frac (X) (sh) (i j : ↥J) (ki kj) (k : ℕ) (x)
    (hx : o.scoreL hs v hi J X sh i j ki kj (o.paperEquiv p ι κ S J
      ((o.paper p ι κ S J).lim.frac p k x)) = 0) (n) :
    (o.scoreHom hs v hi J X sh i j ki kj).f n ((o.paper p ι κ S J).π n x) = 0 := by
  simp only [scoreL, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, Tower.Hom.L_frac] at hx
  have he := congrArg (p^k • ·) hx
  rw [Ob.smul_frac, smul_zero] at he
  rw [← Tower.Hom.π_lim, (map_eq_zero_iff _ (o.parts_flat ..).inc_injective).mp he, map_zero]

lemma frac_mem_range_inspect (k : ℕ) (x)
    (hx : ∀ n, (o.paper p ι κ S J).π n x ∈ (o.graded hs v hi J).space n) :
    o.paperEquiv p ι κ S J ((o.paper p ι κ S J).lim.frac p k x) ∈
      LinearMap.range (o.inspect hs v hi J) := by
  obtain ⟨y, rfl⟩ := ((o.graded hs v hi J).mem_range_lim _).mpr hx
  exact ⟨(o.examTower hs v hi J).lim.frac p k y, by
    rw [inspect, LinearMap.comp_apply, Tower.Hom.L_frac]; rfl⟩

lemma mem_range_inspect (x) :
    x ∈ LinearMap.range (o.inspect hs v hi J) ↔
      ∀ X (sh : X.Short h) (i j : ↥J), X.face = {i.val, j.val} → ∀ ki kj,
        o.scoreL hs v hi J X sh i j ki kj x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact o.scoreL_inspect hs v hi J y
  · obtain ⟨x, rfl⟩ := (o.paperEquiv p ι κ S J).surjective x
    obtain ⟨k, x, rfl⟩ := (o.paper p ι κ S J).lim.exists_frac x
    exact fun hx => o.frac_mem_range_inspect hs v hi J k x fun n =>
      (o.mem_graded ..).mpr fun X sh i j he ki kj =>
        o.score_zero_of_scoreL_frac hs v hi J X sh i j ki kj k x (hx _ _ _ _ he ..) n

lemma mem_range_inspect_of_tiled {b : ℕ → ℝ} (detect : B.Detects b) (hJ : 4 ≤ J.card)
    {x} (hx : TiledEdges b J h (fun X i j ki kj => ∀ sh, o.scoreL hs v hi J X sh i j ki kj x = 0)) :
    x ∈ LinearMap.range (o.inspect hs v hi J) := by
  obtain ⟨x, rfl⟩ := (o.paperEquiv p ι κ S J).surjective x
  obtain ⟨k, x, rfl⟩ := (o.paper p ι κ S J).lim.exists_frac x
  obtain ⟨lo, up, height, hlo, pairs⟩ := hx
  refine o.frac_mem_range_inspect _ _ _ _ _ _ fun n => detect hs (hi.a n) (hi.l n) hJ _
    ⟨lo, up, height, hlo, fun i j e => ?_⟩
  obtain ⟨X, ki, kj, face, sh, zero, mask⟩ := pairs i j e
  exact ⟨X, ki, kj, face, sh, o.score_zero_of_scoreL_frac hs v hi J X sh i j ki kj k x (zero sh) n,
    mask⟩

end Album.Operates
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
