module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Stride
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Impl.Emit


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

namespace BSD.Depth.Lv
open Pulse

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {r : ℝ} {X Y Z : LCat C r}
    {ρ : Power} {β : Slow} {s t v : Speed}
    {f g : ℕ → (X ⟶ Y)}

namespace Pulse

section
variable (X β s)

abbrev low (N : ℕ) (x : X.ι) :=
  (s:ℝ)*X.d x ≤ threshold β N

/-- Depth cutoff in propagator coordinates. -/
def P (N : ℕ) : X ⟶ X where
  mat := Mat.diag fun x => if low X β s N x then 𝟙 _ else 0
  good := by
    refine ⟨.basic,(),?_⟩
    refine DWt.mask DBound.id (fun _ y x => ?_)
    by_cases h : y = x
    · subst y
      rw [Mat.diag_self, Mat.id_self]
      split <;> simp
    · exact .inr (Mat.diag_ne _ h)

lemma mat_P (N : ℕ) :
    (P X β s N).mat = Mat.diag fun x => if low X β s N x then 𝟙 _ else 0 := rfl

variable {X}

lemma comp_P (a : X ⟶ Y) (N : ℕ) (y x) :
    (a ≫ P Y β s N).mat y x = if low Y β s N y then a.mat y x else 0 := by
  rw [MatSystem.mat_comp, mat_P, Mat.comp_diag_apply]
  split <;> simp

lemma tail_comp (a : X ⟶ Y) (N : ℕ) (y x) :
    ((𝟙 _ - P X β s N) ≫ a).mat y x = if low X β s N x then 0 else a.mat y x := by
  rw [Preadditive.sub_comp, Category.id_comp, MatSystem.mat_sub, MatSystem.mat_comp,
    Mat.sub_apply, mat_P, Mat.diag_comp_apply]
  split <;> simp

lemma twice (a : X ⟶ Y) (N : ℕ) :
    (a ≫ P Y β s N) ≫ P Y β s N = a ≫ P Y β s N := by
  ext y x
  rw [comp_P, comp_P]
  split <;> rfl

end
end Pulse

lemma Stride.trip {I : Type} {u w : I → ℝ} {n : I → ℕ} {f : I → (X ⟶ Y)}
    (h : Stride linear u s t n w f) (hn : ∀ i, 0 < n i) (β : Slow) (N : I → ℕ) :
    Stride linear u s t n (fun i => w i - N i)
      (fun i => ((𝟙 _ - P X β s (N i)) ≫ f i) ≫ P Y β t (N i)) := by
  refine (h.mask ?_).cross hn β N s ?_
  · intro i y x
    rw [comp_P, tail_comp]
    split_ifs <;> simp
  · intro i y x
    rw [linear_units, linear_units, comp_P, tail_comp]
    split_ifs with hy hx
    · exact fun he => False.elim (he rfl)
    · exact fun _ => ⟨le_of_not_ge hx,hy.trans (le_of_not_ge hx)⟩
    · exact fun he => False.elim (he rfl)

/-- A witness for germ realization. -/
structure Stage (C : Type*) [Category* C] [Preadditive C] [CostCat C] (r : ℝ)
    (D : Type*) [Category* D] [Preadditive D] where
  G : Raster C r ⥤ D
  additive : G.Additive
  kill : ∀ ⦃X Y⦄ (f : X ⟶ Y), Raster.tiny f → G.map f = 0

attribute [instance] Stage.additive

variable {D : Type*} [Category* D] [Preadditive D] (d : Stage C r D)

/-- Constant in precision. -/
abbrev Stage.F := lock C r ⋙ d.G

variable [HasTower C]

abbrev screen (X : LCat C r) := (lock C r).obj (stand X)

/-- Germ object. -/
abbrev Stage.star (X : LCat C r) := d.F.obj (stand X)

variable [Linear ℝ C]

/-- Action on germs of a precision family. -/
def Action (p q : ℝ → ℝ) (f : ℕ → (X ⟶ Y)) (a : d.star X ⟶ d.star Y) : Prop :=
  ∃ T : screen X ⟶ screen Y, (∀ N, Emits (f N).mat (rad X p) (rad Y q) (T.series N)) ∧
    d.G.map T = a

variable {d} {p q o : ℝ → ℝ} {a b : d.star X ⟶ d.star Y}

lemma Operates.action {f : X ⟶ Y} {T : stand X ⟶ stand Y}
    (h : Operates f p q T) (d : Stage C r D) :
    Action d p q (fun _ => f) (d.F.map T) :=
  ⟨(lock C r).map T,fun _ => h.emits,rfl⟩

namespace Action

lemma congr (h : Action d p q f a) (e : ∀ N, f N = g N) :
    Action d p q g a := funext e ▸ h

lemma unique (h : Action d p q f a) (k : Action d p q f b) : a = b := by
  obtain ⟨T,h,rfl⟩ := h
  obtain ⟨U,k,rfl⟩ := k
  rw [show T = U from Raster.ext fun N => (h N).unique (k N)]

lemma id : Action d p p (fun _ => 𝟙 X) (𝟙 _) :=
  ⟨𝟙 _,fun _ => Emits.id,d.G.map_id _⟩

lemma add (h : Action d p q f a) (k : Action d p q g b) :
    Action d p q (fun N => f N + g N) (a + b) := by
  obtain ⟨T,h,rfl⟩ := h
  obtain ⟨U,k,rfl⟩ := k
  exact ⟨T + U,fun N => (h N).add (k N),d.G.map_add⟩

lemma neg (h : Action d p q f a) : Action d p q (fun N => - f N) (-a) := by
  obtain ⟨T,h,rfl⟩ := h
  exact ⟨-T,fun N => (h N).neg,d.G.map_neg⟩

lemma sub (h : Action d p q f a) (k : Action d p q g b) :
    Action d p q (fun N => f N - g N) (a - b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma comp [TowerCost C] {g : ℕ → (Y ⟶ Z)} {b : d.star Y ⟶ d.star Z}
    (h : Action d p q f a) (k : Action d q o g b) :
    Action d p o (fun N => f N ≫ g N) (a ≫ b) := by
  obtain ⟨T,h,rfl⟩ := h
  obtain ⟨U,k,rfl⟩ := k
  exact ⟨T ≫ U,fun N => (h N).comp (k N),d.G.map_comp _ _⟩

end Action

variable [TowerCost C]

/-- Existence of action with tiny-weight vanishing conclusion. -/
def Controlled (d : Stage C r D) (w : ℕ → ℝ) (p q : ℝ → ℝ) (g : ℕ → (X ⟶ Y)) : Prop :=
  ∃ a, Action d p q g a ∧ ((∀ N, w N ≤ -(N:ℝ)) → a = 0)

omit [TowerCost C] in
lemma Controlled.dead (h : Controlled d (fun N => -(N:ℝ)) p q g) :
    Action d p q g 0 :=
  let ⟨_,ha,k⟩ := h
  k (fun _ => le_rfl) ▸ ha

variable [CostLinear ℝ C] {w : ℕ → ℝ} {m : ℕ → ℕ}

private lemma on_part {l : ℕ → Label} {w' : ℕ → ℝ}
    (h : LWt r cost l w' (fun N => (f N).mat)) (hw : ∀ N, w N ≤ 0)
    {c : ℝ} (hc : 0 < c) (D₀ : ℝ) (ρ : Power)
    (pay : ∀ N y x, (g N).mat y x ≠ 0 →
      (f N).mat y x = (g N).mat y x ∧
      w' N + p (X.d x) + (l N).phi (X.d x) (Y.d y) - q (Y.d y) ≤
        w N + D₀ - c * (|(X.d x:ℝ)|^ρ.val + |(Y.d y:ℝ)|^ρ.val)) :
    Controlled d w p q g := by
  refine (Impl.emit_rpow (S := localSys C r) (F := fun N => (g N).mat) (w := w)
    (r := fun _ => ()) (p := fun _ => rad X p) (q := fun _ => rad Y q)
    h.source h.target (.const _ hc) ρ.pos ρ.le ?_).elim fun hw' he => ?_
  · apply WSys.Good.glue (fun e => (g e.i).mat e.y e.x = 0)
    · exact WSys.Good.zero.congr fun e => e.property.symm
    · refine ((h.entries.reindex Subtype.val).of_le_add (.const _ D₀) ?_).congr
        (fun e => (pay _ _ _ e.property).1)
      intro e
      linarith only [(pay _ _ _ e.property).2]
  · let T : screen X ⟶ screen Y := ⟨_,hw'.of_le hw⟩
    exact ⟨_,⟨T,fun N => (he N).1,rfl⟩, fun hh => d.kill T (hw'.of_le hh)⟩

/-- Within either system: decay in both depths after conjugation. -/
lemma Stride.same (h : Stride ρ cost s t m w f) (hm : ∀ N, 0 < m N)
    (hw : ∀ N, w N ≤ 0) (d : Stage C r D) :
    Controlled d w (geo ρ s) (geo ρ t) f := by
  obtain ⟨p,hp⟩ := (h.shorten (n := fun _ => 1) hm).paced
  obtain ⟨c,hc,B,hB⟩ := (p.fits s t).price
  refine on_part hp hw hc B ρ fun N y x _ => ⟨rfl, ?_⟩
  linarith only [hB (X.d x) (Y.d y) (by exact_mod_cast h.source x) (by exact_mod_cast h.target y)]

/-- High terminal depths are tiny within either system. -/
lemma Stride.tail (h : Stride ρ cost s t m (fun _ => 0) f) (hm : ∀ N, 0 < m N)
    (hr : β.val.val ≤ ρ.val) (v : Speed) (d : Stage C r D) :
    Action d (geo ρ s) (geo ρ t) (fun N => f N - f N ≫ P Y β v N) 0 := by
  obtain ⟨p,hp⟩ := (h.shorten (n := fun _ => 1) hm).paced
  obtain ⟨c,hc,B,hB⟩ := (p.fits s t).price
  obtain ⟨A,hA⟩ := beyond hr v (half_pos hc)
  apply Controlled.dead
  refine on_part hp (fun _ => neg_nonpos.mpr (by positivity))
    (half_pos hc) (A+B) ρ ?_
  intro N y x
  rw [MatSystem.mat_sub, Mat.sub_apply, comp_P]
  split
  · simp
  · next hi =>
    refine fun _ => ⟨(sub_zero _).symm, ?_⟩
    have hx : 0 ≤ (X.d x:ℝ) := by exact_mod_cast h.source x
    have hy : 0 ≤ (Y.d y:ℝ) := by exact_mod_cast h.target y
    specialize hA N _ hy (le_of_not_ge hi)
    rw [← abs_of_nonneg hy] at hA
    linarith only [hA,hB _ _ hx hy,mul_nonneg hc.le (show 0 ≤ |(X.d x:ℝ)|^ρ.val by positivity)]

/-- Return from exponential to slower levels. -/
lemma Stride.cut (h : Stride linear cost s t steps w f) (hw : ∀ N, w N ≤ 0)
    (β : Slow) (v : Speed) (d : Stage C r D) :
    Controlled d w (geo linear s) (geo β v) (fun N => f N ≫ P Y β t N) := by
  obtain ⟨p,hp⟩ := h.paced
  obtain ⟨A,hA⟩ := p.held β s t v
  refine on_part hp hw v.pos A β ?_
  intro N y x
  rw [comp_P]
  split
  · next hi =>
    refine fun _ => ⟨rfl, ?_⟩
    linarith only [hA N (X.d x) _ (by exact_mod_cast h.source x) (by exact_mod_cast h.target y) hi]
  · simp

abbrev Boost (ρ : Power) (s t : Speed) (f : ℕ → (X ⟶ Y)) :=
  Stride ρ cost s t steps (fun _ => 0) f

/-- Action through a terminal-depth cutoff. -/
def Cut (d : Stage C r D) (β : Slow) (t : Speed) (p q : ℝ → ℝ)
    (f : ℕ → (X ⟶ Y)) (a : d.star X ⟶ d.star Y) : Prop :=
  Action d p q (fun N => f N ≫ P Y β t N) a

lemma Stride.keep (h : Stride ρ cost s t m (fun _ => 0) f) (hm : ∀ N, 0 < m N)
    (hr : β.val.val ≤ ρ.val) (v : Speed)
    (ha : Action d (geo ρ s) (geo ρ t) f a) :
    Cut d β v (geo ρ s) (geo ρ t) f a := by
  rw [← sub_zero a]
  exact (ha.sub (h.tail hm hr v d)).congr fun _ => sub_sub_cancel ..

namespace Cut

section
omit [CostLinear ℝ C] [TowerCost C]

lemma action (h : Cut d β t p q f a) :
    Action d p q (fun N => f N ≫ P Y β t N) a := h

lemma congr (h : Cut d β t p q f a) (e : ∀ N, f N = g N) :
    Cut d β t p q g a := funext e ▸ h

lemma unique (h : Cut d β t p q f a) (k : Cut d β t p q f b) : a = b :=
  h.action.unique k

lemma eq (h : Cut d β t p q f a) (k : Cut d β t p q g b) (e : ∀ N, f N = g N) :
    a = b := (h.congr e).unique k

lemma add (h : Cut d β t p q f a) (k : Cut d β t p q g b) :
    Cut d β t p q (fun N => f N + g N) (a + b) :=
  (h.action.add k.action).congr fun _ => (Preadditive.add_comp ..).symm

end

omit [CostLinear ℝ C] in
lemma pre {g : Z ⟶ X} {T : stand Z ⟶ stand X}
    (h : Cut d β t p q f a) (hg : Operates g o p T) :
    Cut d β t o q (fun N => g ≫ f N) (d.F.map T ≫ a) :=
  ((hg.action d).comp h.action).congr fun _ => (Category.assoc ..).symm

lemma jump_pre (h : Cut d β t p q f a) (e : Room X o p) :
    Cut d β t o q f (d.F.map e.jump ≫ a) :=
  (h.pre e.operates).congr fun _ => Category.id_comp _

lemma jump_post (h : Cut d β t p q f a) (e : Room Y q o) :
    Cut d β t p o f (a ≫ d.F.map e.jump) :=
  (h.action.comp (e.operates.action d)).congr fun _ => Category.comp_id _

end Cut

/-- Backwards cutoff map. -/
def Boost.hit (h : Boost linear s t f) (d : Stage C r D) (β : Slow) (v : Speed) :
    d.star X ⟶ d.star Y :=
  (h.cut (fun _ => le_rfl) β v d).choose

lemma Boost.strike (h : Boost linear s t f) (d : Stage C r D) (β : Slow) (v : Speed) :
    Cut d β t (geo linear s) (geo β v) f (h.hit d β v) :=
  (h.cut (fun _ => le_rfl) β v d).choose_spec.1

lemma Cut.leg {u : Speed} (h : Cut d β t p (geo β v) f a)
    (k : Cut d β t p (geo β u) f b) (n : Nursery β d.F Y) :
    a ≫ n.leg v = b ≫ n.leg u := by
  have hl := le_max_left v u
  have hr := le_max_right v u
  rw [← n.rise hl, ← n.rise hr, ← Category.assoc, ← Category.assoc,
    (h.jump_post (.rise _ _ hl)).unique (k.jump_post (.rise _ _ hr))]

/-- Paths ending under cutoff after visiting (at a specified time)
above cutoff give zero. Compose the prefix and suffix propagation
estimates after paying for the crossing. -/
lemma Stride.visit {m n : ℕ → ℕ} {t' : Speed} {g : ℕ → (Y ⟶ Z)}
    (h : Stride linear cost s t m (fun _ => 0) f)
    (k : Stride linear cost t t' n (fun _ => 0) g)
    (hn : ∀ N, 0 < n N) (he : ∀ N, steps N ≤ m N + n N)
    (β : Slow) (v : Speed) (d : Stage C r D) :
    Cut d β t' (geo linear s) (geo β v)
      (fun N => f N ≫ (𝟙 _ - P Y β t N) ≫ g N) 0 := by
  have hv := (h.comp_zero (k.trip hn β (fun N => N))).shorten he
  simp only [zero_sub] at hv
  exact (hv.cut (fun _ => neg_nonpos.mpr (by positivity)) β v d).dead.congr
    fun N => by rw [Category.assoc, twice, Category.assoc (f N)]

namespace Cut

variable (h : Cut d β t (geo linear s) (geo β v) f a)
    (hf : Boost linear s t f)
include h hf

/-- Commute through a final block; the two cutoff errors disappear
by `Stride.tail` and `Stride.visit`. -/
lemma post {g : Y ⟶ Z} {T : stand Y ⟶ stand Z} {t' v' : Speed}
    (hs : Slack g linear t t') (ht : Slack g β v v')
    (hg : Operates g (geo β v) (geo β v') T) :
    Cut d β t' (geo linear s) (geo β v') (fun N => f N ≫ g) (a ≫ d.F.map T) := by
  have k := (ht.stride cost).keep (β := β) (fun _ => Nat.one_pos) le_rfl t' (hg.action d)
  have c : Cut d β t' _ _ (fun N => (f N ≫ P Y β t N) ≫ g) (a ≫ d.F.map T) :=
    (h.action.comp k.action).congr fun _ => (Category.assoc ..).symm
  have e := hf.visit (hs.stride cost) (fun _ => Nat.one_pos)
    (fun _ => Nat.le_add_right ..) β v' d
  rw [← add_zero (a ≫ _)]
  refine (c.add e).congr fun _ => ?_
  simp

lemma pivot {g : Y ⟶ Y} {T : stand Y ⟶ stand Y}
    (hs : Slack (g - 𝟙 _) linear t t) (ht : Slack (g - 𝟙 _) β v v)
    (hg : Operates g (geo β v) (geo β v) T) :
    Cut d β t (geo linear s) (geo β v) (fun N => f N ≫ g) (a ≫ d.F.map T) := by
  simpa only [d.F.map_sub,d.F.map_id,Preadditive.comp_sub,Category.comp_id,sub_add_cancel]
    using (h.post hf hs ht (hg.sub Operates.id)).add h

end Cut
end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
