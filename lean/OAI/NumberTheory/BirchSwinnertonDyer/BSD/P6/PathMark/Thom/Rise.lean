module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Ticket

/-!
# The two bottom degrees
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate M

open CategoryTheory Character Mesh Cord Function

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {r : ℕ} {T : Dia (Bfun R r)} {d : ℤ} (y : T.Intro (-d)) (p : Tip T)
variable (x : R →+* Qbar)

local notation "z₀" => y.tag (VI.gl R r)
local notation "F" => climb k a ha y
local notation "A" => air k a ha y
local notation "i" => (2*(r:ℤ)-1)
local notation "j" => (2*(r:ℤ))
local notation "π" => Dia.Hom.π (arrow k a ha z₀)
local notation "pin₀" => pin k a ha z₀

variable (eqn : d + 2*k + 1 = 2*r-1)

private lemma side_seq {D E C : Dia (QP R)} {n s} (f : D.Hom E n) (g : E.Hom C s) (u) :
    side x (f.seq g) u = side x f (side x g u) :=
  DFunLike.congr_fun (Dia.Hom.ev_seq f g ((Sing ℚ).pre (QP.ptFunctor (arch x)))) u

local notation "up₀" => Dia.up (Dia.of (B k a)) d

private lemma side_les :
    DG.LES (side x (arrow k a ha z₀)) (side x π) (side x (gate k a ha y)) :=
  (arrow k a ha z₀).les ((Sing ℚ).pre (QP.ptFunctor (arch x)))

abbrev raft (d : ℤ) : (Dia.of (B0 k)).BQ.Hom (fiber x (base k a d)) d :=
  (side x ((Dia.of (B k a)).up d)).composeRight (seam a x (Dia.of (B0 k)))

lemma raft_bij : Bijective (raft k a x d) :=
  let up : Bijective (side x up₀) := (Dia.of (B k a)).ev_up_bijective d ((Sing ℚ).pre (QP.ptFunctor (arch x)))
  up.comp (seam_bij a x (Dia.of (B0 k)))

include eqn in
lemma gate_fiber_inj :
    Injective ((side x (gate k a ha y)).sliceQ j) := by
  refine DG.injective_sliceMap_of_exact (side_les k a ha y x).right ?_ _ (add_zero _)
  intro u du
  obtain ⟨v,dv,rfl⟩ := (raft k a x d).lift_deg du ((raft_bij k a x).2 u)
  rw [Space.le (k+1) (by omega) dv,map_zero]

private abbrev ink (k) : (Dia.of (B0 k)).BQ.slice (2*k) :=
  ⟨(Space.slice (k+1) k).eval,(Space.pure_slice (k+1) k).eval_deg⟩

private lemma ink_line : Bijective (LinearMap.toSpanSingleton ℚ _ (ink k)) := by
  have ne : (ink k).val ≠ 0 := Space.eval_slice_ne (Nat.lt_succ_self k)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q e
    exact (smul_eq_zero.mp (show q • (ink k).val = 0 from congrArg Subtype.val e)).resolve_right ne
  · intro z
    obtain ⟨q,e⟩ := Space.thin (ink k).2 ne z.2
    exact ⟨q,Subtype.ext e.symm⟩

abbrev ribbon : M A point :=
  (pinAir k a ha y).m ≫ᵐ paper k a ha

include eqn in
lemma ribbon_pure : (ribbon k a ha y).Pure i k :=
  ((pinAir k a ha y).pure_m.comp (pure_paper ..)).rez (by ext <;> dsimp <;> omega)

abbrev pinLine := LinearMap.toSpanSingleton ℚ _ ((ribbon k a ha y).evalPiece i)

include eqn in
private lemma pinLine_eq (q : ℚ) : (pinLine k a ha y q).val =
    ((pin₀).restrict a ha).BQ ((oB k a ha).BQ (q • (ink k).val)) := by
  change q • ((ribbon k a ha y).evalPiece i).val = _
  rw [(ribbon_pure k a ha y eqn).evalPiece_val,ribbon,eval_comp,pull_m,eval_paper]
  simp only [map_rat_smul]
  rfl

include eqn in
private lemma pinLine_fiber (q : ℚ) :
    lower a ha x F (pinLine k a ha y q).val =
      side x π (raft k a x d (q • (ink k).val)) := by
  rw [pinLine_eq k a ha y eqn, ← side_lower, pin, side_seq,
      raft, DG.Hom.composeRight_apply]
  exact congrArg (fun z => side x π (side x up₀ z))
    (seam_lower a ha x (Dia.of (B0 k)) (q • (ink k).val)).symm

include eqn p in
lemma gen_fiber : Bijective ((lower a ha x F).sliceQ i ∘ₗ pinLine k a ha y) := by
  have b : Bijective ((raft k a x d).sliceMap (2*k) _ rfl) :=
    ⟨DG.Hom.injective_sliceMap _ (raft_bij k a x).1 ..,
     DG.Hom.surjective_sliceMap _ (raft_bij k a x).2 _ _ rfl⟩
  have ge := cabin_ge k a ha x p
  have c := (side_les k a ha y x).rotate.bijective_sliceMap (2*k+d) i (by omega)
    (ge (by omega)) (ge (by omega))
  refine Eq.mpr (congrArg Bijective ?_) (c.comp (b.comp (ink_line k)))
  exact funext fun q => Subtype.ext (pinLine_fiber k a ha y x eqn q)

include eqn in
lemma baseCup (z : (QP.spec a ha).BQ.slice 1) :
    -(slot k a ha y z).val = (F).bqBaseCup a ha z.val (pinLine k a ha y 1).val := by
  rw [pinLine_eq k a ha y eqn,one_smul,slot_apply k a ha y eqn]
  have par : (QP.spec a ha).BQ.par (1+d) z.val = -z.val := by
    rw [DG.Deg.par (DG.mem_slice.mp z.2), tw, _root_.ite_eq_right]
    rw [Int.even_iff]
    omega
  have t := (pin₀).bqBaseCup a ha z.val ((oB k a ha).BQ (ink k).val)
  rw [Dia.bqBaseCup_of, par, map_neg] at t
  exact neg_eq_iff_eq_neg.mpr t

include eqn in
lemma pinLine_seam :
    lower a ha x F (pinLine k a ha y 1).val =
      side x pin₀ (seam a x (Dia.of (B0 k)) (Space.slice (k+1) k).eval) := by
  rw [pinLine_eq k a ha y eqn, ← side_lower, one_smul, seam_lower a ha]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
