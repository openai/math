module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Fork

/-!
# Degree on the diagonal

Under a doubled reference the diagonal chip has degree of the single
copy. Use an invertible shear. It is both a mix (rational slot matrix)
and a wire, so we can read in glasses. The doubled reference is fixed:
its two pieces agree and the shear is identity plus a cross-copy.

This yields graph costs for decorated permutations (next file).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02 Wire

section

variable {F : Frame} (A : F) {ι κ τ : Type} {I J : Slots}

lemma rat_fwd (e : ι → κ) : ∃ x, rat A x = fwd A e := by
  classical
  refine ⟨Matrix.of (fun j i => if j = e i then 1 else 0), ?_⟩
  ext j i : 1
  simp [fwd_apply]

lemma rat_back (e : ι → κ) : ∃ x, rat A x = back A e := by
  obtain ⟨x,h⟩ := rat_fwd A e
  exact ⟨x.transpose, congrArg Matrix.transpose h⟩

lemma rat_mul [Fintype κ] (y : Matrix τ κ ℚ) (x : Matrix κ ι ℚ) :
    rat A (y * x) = rat A y * rat A x := Matrix.map_mul

lemma rat_one [DecidableEq ι] : rat A (1 : Matrix ι ι ℚ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

lemma rat_add (x y : Matrix κ ι ℚ) : rat A (x + y) = rat A x + rat A y :=
  Matrix.map_add _ (map_add _) _ _

lemma rat_zero {x : Matrix κ ι ℚ} (hx : rat A x = 0) : x = 0 := by
  ext j i
  apply (algebraMap ℚ (Entry A)).injective
  simp only [Matrix.zero_apply,map_zero]
  rw [← rat_apply,hx,Matrix.zero_apply]

def mixer (I : Slots) [DecidableEq I] (g : I.GLQ) : Wire A I I :=
  rat A (LinearMap.toMatrix' g.toLinearMap)

lemma mixer_apply (I : Slots) [DecidableEq I] (g : I.GLQ) (i j) :
    mixer A I g i j = algebraMap ℚ _ (g (Pi.single j 1) i) := by
  rw [mixer,rat_apply,LinearMap.toMatrix'_apply]
  rfl

lemma mixer_shear [DecidableEq I] (x : Matrix I I ℚ) (hx : x*x = 0) :
    ∃ g, mixer A I g = 1 + rat A x := by
  let g : I.GLQ := LinearEquiv.ofLinearMap (Matrix.toLin' (1+x)) (Matrix.toLin' (1-x))
    (by rw [← Matrix.toLin'_mul, mul_sub,mul_one,add_mul,hx,add_zero,one_mul,
          add_sub_cancel_right,Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, sub_mul,one_mul,mul_add,hx,add_zero,mul_one,
          add_sub_cancel_right,Matrix.toLin'_one])
  refine ⟨g,?_⟩
  change rat A (LinearMap.toMatrix' (Matrix.toLin' (1+x))) = _
  rw [LinearMap.toMatrix'_toLin',rat_add,rat_one]

lemma cross_zero {l r : ι → τ} [Fintype ι] [Fintype τ] (h : Fork l r) :
    (fwd A r * back A l) * (fwd A r * back A l) = 0 := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (back A l),h.lr,Matrix.zero_mul,Matrix.mul_zero]

lemma mixer_cross [DecidableEq J] {l r : I → J} (h : Fork l r) :
    ∃ g, mixer A J g = 1 + fwd A r * back A l := by
  obtain ⟨x,hx⟩ := rat_fwd A r
  obtain ⟨y,hy⟩ := rat_back A l
  rw [← hx,← hy,← rat_mul]
  apply mixer_shear
  apply rat_zero A
  rw [rat_mul,rat_mul,hx,hy]
  exact cross_zero A h

variable {A} [Copies F] {W : Web F} [Lat W] [Blocks W] {d : Band}

lemma read_mixer (m : Glass W A d) (I : Slots) [DecidableEq I] (g : I.GLQ)
    (x : SlotPane W A d I) :
    m.read (Pane.mix I g x) = (m.read x).map (m.play (mixer A I g)) := by
  have e : (LinearMap.toMatrix' g.toLinearMap).mulVecLin = g.toLinearMap :=
    Matrix.toLin'_toMatrix' _
  rw [mixer,m.play_rat,e]
  exact m.read_mix I g x

lemma mix_cross_fixed [Polished W] [DecidableEq J] {l r : I → J}
    (h : Fork l r) (g : J.GLQ) (hg : mixer A J g = 1 + fwd A r * back A l)
    {x : Row W A I} {y} (p : Row.Piece l x y) (q : Row.Piece r x y) (cy : Capped y) :
    mix J g y = y := by
  obtain ⟨d,c⟩ := Band.exists_holds cy
  let m := mirror W A d
  let X : SlotPane W A d I := ⟨x,p.cap c⟩
  let Y : SlotPane W A d J := ⟨y,c⟩
  have a := (Row.piece_iff m l X Y).mp p
  have b := (Row.piece_iff m r X Y).mp q
  let f := fwd A r * back A l
  have t (v) (hv : v ∈ m.read Y) : m.play f v ∈ m.read Y := by
    unfold f
    rw [m.play_mul,LinearMap.comp_apply]
    exact b.extend (a.down ⟨v,hv,rfl⟩)
  suffices Pane.mix J g Y = Y from congrArg Pane.val this
  apply m.injective
  rw [read_mixer,hg,map_add,m.play_one]
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact (m.read Y).add_mem hv (t v hv)
  · intro v hv
    refine ⟨_, (m.read Y).sub_mem hv (t v hv), ?_⟩
    unfold f
    rw [LinearMap.add_apply, LinearMap.id_apply, map_sub, ← LinearMap.comp_apply, ← m.play_mul,
      cross_zero A h]
    simp

end

namespace Chip

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A : S.F}
variable [Polished S.X] [Cell.ExactTheory]

lemma row_map_mixer (I : Slots) [DecidableEq I] (g : I.GLQ)
    (x : Chip S A I) (h : Nonempty I) :
    (map (mixer A I g) x).tile.row h = mix I g (x.tile.row h) := by
  suffices (map (mixer A I g) x).pane h = Pane.mix I g (x.pane h)
    from congrArg Pane.val this
  apply (model S A).injective
  rw [← read_eq, read_map, read_eq x h]
  exact (read_mixer (model S A) I g (x.pane h)).symm

variable [∀ v, Polished (S.Y v)]

lemma deg_cross_slots (I J : Slots) [DecidableEq J] {l r : I → J} (h : Fork l r)
    (d : Dye S A I) (y : Chip S A J) :
    deg (Dye.pair h d d) (map (1 + fwd A r * back A l) y) =
      deg (Dye.pair h d d) y := by
  obtain ⟨g,hg⟩ := mixer_cross A (I := I) (J := J) h
  let z := Dye.pair h d d
  have i : Nonempty I := inferInstance
  have j : Nonempty J := inferInstance
  have e : (fun v => mix J g (z.ref j v)) = z.ref j := by
    funext v
    exact mix_cross_fixed (I := I) (J := J) h g hg
      (Dye.pair_left h d d v i) (Dye.pair_right h d d v i) ((z.valid j).cap v)
  have a := S.val_mix J g (z.ref j) (y.tile.row j)
  rw [e] at a
  rw [← hg, deg_eq _ _ j, deg_eq _ _ j, row_map_mixer]
  exact congrArg _ a

variable {ι τ : Type} [Fintype ι] [Fintype τ] {l r : ι → τ}

lemma deg_cross [DecidableEq τ] (h : Fork l r) (d : Dye S A ι) (y : Chip S A τ) :
    deg (Dye.pair h d d) (map (1 + fwd A r * back A l) y) =
      deg (Dye.pair h d d) y := by
  cases isEmpty_or_nonempty ι with
  | inl i =>
    have : IsEmpty τ := ⟨fun j => (h.cover j).elim (fun e => i.false e.choose) (fun e => i.false e.choose)⟩
    rw [deg_empty,deg_empty]
  | inr i => exact deg_cross_slots (tray _ i) (tray _ (i.map l)) h d y

theorem deg_diagonal (h : Fork l r) (d : Dye S A ι) {x : Chip S A ι} (hx : x.Reg) :
    deg (Dye.pair h d d) (map (fwd A l + fwd A r) x) = deg d x := by
  classical
  have e : (1 + fwd A r * back A l) * fwd A l = fwd A l + fwd A r := by
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,h.ll,Matrix.mul_one]
  rw [← e,map_mul,deg_cross,← pair_bot h,deg_pair h d d hx reg_bot,deg_bot,add_zero]

end Chip
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
