module
public import OAI.NumberTheory.EllipticRank.Down.Mast

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square Square.Shield HX Pas Assembly
set_option synthInstance.maxSize 4096

namespace Prism.Rotor

class _root_.OAI.NumberTheory.RankCircuits.Keeps (z : Archive) : Prop where
  law : Wear z.main.toPlates

attribute [local instance] laneIdx

variable {z : Archive} [Keeps z] {s : Slot} {p : HPrime}
variable {m : ℕˢ} {D : Rotor z.Spect m}

local notation "Y" => z.main.Y s p Mode.sep
local notation "board" => z.hawser.hot s p Mode.sep

structure Runout (D : Rotor z.Spect m) (lo hi : Line z.Spect) (V W : (Y).Sub) : Prop where
  slope (i j) : lo i ≤ hi j + (hval (D.index i) - hval (D.index j))
  bound (i) : lo i ≤ s.m z.main.n
  high (b : Pas.Swatch z.Spect) (a : ℕˢ) (h : ∀ i, b i = std true → a ≤ hi i) :
    ((board).mask b).image W ≤ z.main.tailY s p Mode.sep a
  low (b : Pas.Swatch z.Spect) (a : ℕˢ) (h : ∀ i, b i = std true → lo i ≤ a) :
    ∃ T : (Y).Sub, T ≤ z.main.tailY s p Mode.sep a ∧
      T.Free z.main.B
        (z.main.unit * z.main.G.res s.mu - z.main.unit * z.main.G.res (z.main.notch s a).mu) ∧
      ((board).mask b).image T ≤ V

omit [Keeps z] in
lemma by_fan {P : z.Spect → Prop} (h : ∀ i : z.main.L, P (ifst i)) : ∀ i, P i := by
  have r : Nonempty (Rest z) := inferInstance
  intro i; simpa using (h (ipair i r.some))

omit [Keeps z] in
lemma sel_fan (l : Line z.Spect) (b) (i) :
    select (fan z l) b i = select l b (ifst i) := by standardize; rfl

lemma Valid.guard (hs : z.main.Live s) (hp : z.main.Has p) (h : D.Valid s.t)
    (w : D.Sized) (T : Torch z) (e : Shelters T p)
    {lo hi V W} (r : Runout D lo hi (s:=s) (p:=p) V W) :
    let g := T.hot s p Mode.sep (T.pivot (-D.k))
    (g.image (((board).seat D.encode).image W)).leak (z.main.prismY s p) ≤
      (((board).seat D.encode).image V).leak (z.main.prismY s p) := by
  obtain ⟨a,M,Q,m1,n1,mn,cross,slide⟩ := T.spin_frame p
  obtain ⟨U,N,B,f,k,g,j⟩ := h.triangle w
  let t : Shield.Deck z.main.toPlates := {
    s := s, live := hs, p := p, has := hp
    index := fan z (rankLine D)
    E := riseMatrix z D.encode
    F := riseMatrix z D.decode
    w := mahDenom span
    positive := weight_posNat
    charge := weight_ok z p
    undo := by rw [← rise_mul,h.decode_encode w,rise_weight]
    U := riseMatrix z U
    N := riseMatrix z N
    B := riseMatrix z B
    factor := by rw [← rise_mul,f]
    inverse := by rw [← rise_mul,k,rise_weight]
    upper := by dsimp only at g; standardize with g; exact g
    lower := by dsimp only at j; standardize with j; exact j
    J := _
    f := T.wave a
    label := core z
    k := charge z (-D.k)
    tensor := e a
    order l u d ap := by

      rw [← rise_mask,← rise_mask,← rise_mul,← rise_mul,square_rise,square_rise]
      apply h.mast_order w
      unfold Apart
      refine by_fan fun i => by_fan fun v => ?_
      simpa only [sel_fan,fan_apply,rankLine_apply] using ap i v
  }
  dsimp only
  rw [pivot_sep T hs hp]
  have enc : (board).seat D.encode = t.encode := by
    unfold Shield.Deck.encode
    dsimp only [t]
    rw [front_rise]
    rfl
  rw [enc]
  apply Keeps.law t _ M _ (fan z lo) (fan z hi)
  · have mask (b) : t.mask b = (board).mask (select (rankLine D) b) := by
      unfold Shield.Deck.mask
      dsimp only [t]
      rw [← rise_mask,front_rise]
      rfl
    constructor
    · intro i j; simpa only [t,fan_apply,rankLine_apply] using r.slope (ifst i) (ifst j)
    · intro i; simpa only [t,fan_apply] using r.bound (ifst i)
    · intro b a h
      rw [mask]
      apply r.high
      refine by_fan fun i => ?_
      simpa only [t,sel_fan,fan_apply] using h i
    · intro b a h
      rw [mask]
      apply r.low
      refine by_fan fun i => ?_
      simpa only [t,sel_fan,fan_apply] using h i

  · refine ⟨pivot_sea ..,m1,cross _,?_,?_,?_⟩
    · have y := z.main.valid_sep
      change (z.main.verY s p Mode.sep .sep M).Bijective
      apply Hom.Bijective.of_comp_outer (g := z.main.verY s p Mode.sep .sep Q)
      rw [← z.main.verY_mul hs hp y y y (z.main.fliesV m1 ..) (z.main.fliesV n1 ..), mn]
      exact z.main.natY_bij hs hp y (groupOrder_pos _) (by trop)
    · dsimp only [t]; rw [front_rise]; exact slide _
    · intro b; dsimp only [t]; rw [← rise_mask,front_rise]; exact slide _
