module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MotionMeet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tidy

/-!
# Tidy motions

A motion is tidy if it is represented by a tidy saturated transformation
of some nonnegative shift of scaled-moderate mass. Tidiness is preserved
by ring operations (even sums of scaled-moderate size).

Crucially any representative of a tidy motion, with shift of scaled-moderate
width, is automatically tidy.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open P2 Rect SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory

variable {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
variable {R : Type*} [Ring R] {I J : Type}
variable {S : I → Subring R}
variable {U V W : ∀ i, P ⥤ RawOver (S i)}
variable {L : Plot R} {b : Budget I}

def TidyMotion (L : Plot R) (b : Budget I) (x : ∀ i, Motion (V i) (W i)) : Prop :=
  ∃ d : I → P, (∀ i, 0 ≤ d i) ∧
    ∃ f : ∀ i, Sat (V i) (W i) (d i), (∀ i, (f i).motion = x i) ∧ TidySat L b f

theorem TidySat.motion {d : I → P} {f : ∀ i, Sat (V i) (W i) (d i)}
    (h : TidySat L b f) (hd : WidthOK b (fun i => (d i)⁺)) :
    TidyMotion L b (fun i => (f i).motion) :=
  ⟨_, (fun _ => posPart_nonneg _), _, (fun _ => Sat.relax_motion _ _),
    h.relax hd (fun _ => le_posPart _)⟩

namespace TidyMotion

variable {x y : ∀ i, Motion (V i) (W i)}

theorem congr (h : TidyMotion L b x) (he : ∀ i, x i = y i) : TidyMotion L b y :=
  funext he ▸ h

theorem reindex (h : TidyMotion L b x) (r : J → I) {c} (le : (b.comp r).Le c) :
    TidyMotion L c (fun j => x (r j)) :=
  let ⟨_, hd, _, e, hf⟩ := h
  ⟨_, (fun j => hd (r j)), _, (fun j => e (r j)), hf.reindex r le⟩

theorem pull (h : TidyMotion L b x) (r : J → I) :
    TidyMotion L (b.comp r) (fun j => x (r j)) :=
  h.reindex r .rfl

theorem zero (hV : Tidy L b V) (hW : Tidy L b W) :
    TidyMotion L b (fun i => (0 : Motion (V i) (W i))) :=
  ⟨_, (fun _ => le_rfl), _, (fun _ => Motion.motion_zero),
    TidySat.zero hV hW (.zero _)⟩

theorem one (hV : Tidy L b V) :
    TidyMotion L b (fun i => (1 : Motion (V i) (V i))) :=
  ⟨_, (fun _ => le_rfl), _, (fun _ => rfl), TidySat.id hV⟩

theorem neg (hx : TidyMotion L b x) : TidyMotion L b (fun i => - x i) :=
  let ⟨_, hd, _, e, hf⟩ := hx
  ⟨_, hd, _, (fun i => by simp [e]), hf.neg⟩

theorem comp {y : ∀ i, Motion (W i) (U i)}
    (hx : TidyMotion L b x) (hy : TidyMotion L b y) :
    TidyMotion L b (fun i => (x i).comp (y i)) :=
  let ⟨_, hd, _, ff, hf⟩ := hx
  let ⟨_, he, _, gg, hg⟩ := hy
  ⟨_, (fun i => add_nonneg (hd i) (he i)), _,
    (fun i => by rw [Motion.motion_comp, ff, gg]), hf.comp hg⟩

theorem mul {x y : ∀ i, Motion (V i) (V i)}
    (hx : TidyMotion L b x) (hy : TidyMotion L b y) :
    TidyMotion L b (fun i => x i * y i) :=
  hy.comp hx

theorem add (hx : TidyMotion L b x) (hy : TidyMotion L b y) :
    TidyMotion L b (fun i => x i + y i) :=
  let ⟨_, hd, _, ff, hf⟩ := hx
  let ⟨_, he, _, gg, hg⟩ := hy
  let w := hf.width.add hg.width
  ⟨_, (fun i => add_nonneg (hd i) (he i)), _, (fun i => by simp [ff, gg]),
    (hf.relax w (fun i => le_add_of_nonneg_right (he i))).add
      (hg.relax w (fun i => le_add_of_nonneg_left (hd i)))⟩

theorem sub (hx : TidyMotion L b x) (hy : TidyMotion L b y) :
    TidyMotion L b (fun i => x i - y i) :=
  (hx.add hy.neg).congr (fun _ => (sub_eq_add_neg ..).symm)

theorem toSat [Flexible P] (hx : TidyMotion L b x) (hW : Tidy L b W)
    {d : I → P} (hd : WidthOK b d) {f : ∀ i, Sat (V i) (W i) (d i)}
    (eq : ∀ i, (f i).motion = x i) : TidySat L b f := by
  obtain ⟨e, _, g, ee, hg⟩ := hx
  choose k kk using fun i =>
    Motion.Admits.inf (d := d i) (e := e i) (m := x i)
      ⟨_,eq i⟩ ⟨_,ee i⟩ (hW.binary i)
  let := fun i => (hW.binary i).monic
  have hk : TidySat L b k := by
    apply TidySat.of_relax hW (fun _ => inf_le_right)
    convert hg using 1
    funext i
    exact Sat.motion_injective (by simp [kk,ee])
  convert hk.relax hd (fun _ => inf_le_left) using 1
  funext i
  exact Sat.motion_injective (by simp [eq,kk])

theorem repr [Flexible P] (hx : TidyMotion L b x) (hW : Tidy L b W)
    {d : I → P} (hd : WidthOK b d) (h : ∀ i, (x i).Admits (d i)) :
    TidySat L b (fun i => (x i).repr (h i)) :=
  hx.toSat hW hd (fun _ => Motion.repr_motion ..)

theorem sum (hV : Tidy L b V) (hW : Tidy L b W)
    {n : I → Type} [∀ i, Fintype (n i)] (x : ∀ i, n i → Motion (V i) (W i))
    (hn : ScaledModerate b.v b.T (fun i => Fintype.card (n i)))
    (hx : TidyMotion L (b.comp Sigma.fst) (fun ij : Σ i, n i => x ij.1 ij.2)) :
    TidyMotion L b (fun i => ∑ j, x i j) := by
  classical
  obtain ⟨d, hd, f, ff, hf⟩ := hx
  let e := fun i => ∑ j, d ⟨i,j⟩
  have he : WidthOK b e := by
    apply WidthOK.of_bound (ScaledModerate.sum (fun i j => (mass (d ⟨i,j⟩))⁺) hn hf.width.sm)
    intro i
    rw [show e i = _ from rfl, map_sum]
    exact Finset.sum_le_sum (fun _ _ => le_posPart _)
  have le (ij) : d ij ≤ e ij.1 := by
    obtain ⟨i,j⟩ := ij
    exact Finset.single_le_sum (f := fun j => d ⟨i,j⟩) (fun _ _ => hd _) (Finset.mem_univ j)
  refine ⟨e, fun _ => Finset.sum_nonneg (fun _ _ => hd _),
    _, fun i => ?_, TidySat.sum hV hW he (n := fun i => ⟨n i⟩) hn
      (fun i j => (f ⟨i,j⟩).relax (le _)) (hf.relax (he.pull Sigma.fst) le)⟩
  simp [ff]

theorem nsmul (hx : TidyMotion L b x) (hV : Tidy L b V) (hW : Tidy L b W)
    {n : I → ℕ} (hn : ScaledModerate b.v b.T (fun i => n i)) :
    TidyMotion L b (fun i => n i • x i) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
    sum hV hW (fun i (_ : Fin (n i)) => x i) (by simpa) (hx.pull _)

theorem natCast (hV : Tidy L b V) {n : I → ℕ}
    (hn : ScaledModerate b.v b.T (fun i => n i)) :
    TidyMotion L b (fun i => (n i : Motion (V i) (V i))) := by
  simpa using (one hV).nsmul hV hV hn

theorem indicator (hV : Tidy L b V) (hW : Tidy L b W)
    (p : I → Prop) [DecidablePred p]
    (h : TidyMotion L (b.comp Subtype.val) (fun i : Subtype p => x i)) :
    TidyMotion L b (fun i => if p i then x i else 0) := by
  refine (sum hV hW (fun i (_ : { _k : Unit // p i }) => x i) ?_ ?_).congr ?_
  · apply (ScaledModerate.const _ _ 1).of_le
    intro i
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact_mod_cast Fintype.card_le_one_iff.mpr (fun _ _ => Subsingleton.elim ..)
  · exact h.pull (fun (ij : Σ i, { _k : Unit // p i }) => ⟨ij.1,ij.2.prop⟩)
  · intro i
    by_cases hpi : p i <;> simp [hpi]

theorem cases (hV : Tidy L b V) (hW : Tidy L b W) (p : I → Prop)
    (h : TidyMotion L (b.comp Subtype.val) (fun i : Subtype p => x i))
    (g : TidyMotion L (b.comp Subtype.val) (fun i : {i // ¬ p i} => x i)) :
    TidyMotion L b x := by
  classical
  refine ((indicator hV hW p h).add (indicator hV hW _ g)).congr ?_
  intro i
  by_cases hp : p i <;> simp [hp]

end TidyMotion

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
