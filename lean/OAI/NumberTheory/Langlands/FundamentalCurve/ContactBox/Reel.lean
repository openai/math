module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Tint
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Line
public import OAI.NumberTheory.Langlands.WireSys.Sub
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Exposure

/-!
# Multisector wire data and its raw stage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open scoped Ac

variable {R : Ac.{0}} [Tensor R]

/-- Data to manufacture stages at combinations of sectors. `wind` wraps a cut from a
coefficient wire onto a sector wire; on clear inputs it is cylindrification. -/
structure Reel (S : WireSys R) (K : Type) [TopologicalSpace K] [MeasurableSpace K] where
  Color : Type
  σ : Color → Cartridge
  W : Cartridge → R
  clear : S.Sub
  dial (r : Color) (d : ℝ) (t : ℝ) : S.pred (W ((σ r).slot d))
  rail (c : Cartridge) (b : Bool) (a : ℝ) : S.pred (W c)
  film (c : Cartridge) (A : Light K) : S.pred (W c)
  wind (r : Color) (d : ℝ) {U : R} : S.pred U → S.pred (U ⊗ₒ W ((σ r).slot d))

namespace Reel

variable {S : WireSys R} {K : Type} [TopologicalSpace K] [MeasurableSpace K] (z : Reel S K)

abbrev slot (r : z.Color) (d : ℝ) := (z.σ r).slot d

structure Valid : Prop where
  pos (r) : 0 < (z.σ r).width
  mass {c : Cartridge} : 0 < c.width → 0 < S.mass (z.W c)
  dial (r) {d} (h : 0 < d) (t) : z.clear.mem (z.dial r d t)
  rail {c : Cartridge} (h : 0 < c.width) (b a) : z.clear.mem (z.rail c b a)
  wind (r) {d} (h : 0 < d) {U} (x : S.pred U) : z.clear.mem (z.wind r d x)
  cylinder (r) {d} (h : 0 < d) {U} {x : S.pred U} (hx : z.clear.mem x) :
    z.wind r d x = S.ten.cyl _ x
  place (r) {d} (h : 0 < d) {X Y : Ctx Cartridge} (e : X.Emb Y) (x) :
    put z.W S.ten (e.pair (.refl (.leaf (z.slot r d)))) (z.wind r d x) =
      z.wind r d (put z.W S.ten e x)
  rk_rail {c : Cartridge} (h : 0 < c.width) (b a) (ha : 0 ≤ a) (le : a ≤ c.width) :
    rk (rev (z.rail c b a)) = (c.width - a)/c.width
  compl_rail {c : Cartridge} (h : 0 < c.width) (a b) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = c.width) :
    IsCompl (z.rail c false a) (z.rail c true b)

lemma put_clear {X Y : Ctx Cartridge} (e : X.Emb Y) {x} (h : z.clear.mem x) :
    z.clear.mem (put z.W S.ten e x) :=
  z.clear.map _ (z.clear.cyl _ h)

variable {I C : Type} [Finite I] [Finite C] (l : Line z.σ I C)

abbrev room := l.ctx.eval z.W

lemma Valid.room {z : Reel S K} (h : z.Valid) (l : Line z.σ I C) :
    0 < S.mass (z.room l) :=
  eval_mass _ (fun a => by
    have p := l.pos h.pos a
    exact h.mass p)

def cut : Seed K I C → S.pred (z.room l)
  | .axis i t => put z.W S.ten (l.lane i) (z.dial (l.shade i) (l.w i) t)
  | .rail c b a => put z.W S.ten (l.car c) (z.rail (l.v.label c) b a)
  | .packet i c A => put z.W S.ten (l.both i c) (z.wind (l.shade i) (l.w i) (z.film (l.v.label c) A))

lemma Valid.cut {z : Reel S K} (h : z.Valid) (l : Line z.σ I C) (g) :
    z.clear.mem (z.cut l g) := by
  cases g with
  | axis => exact z.put_clear _ (h.dial _ (l.w.pos _) _)
  | rail => exact z.put_clear _ (h.rail (l.v.pos _) ..)
  | packet => exact z.put_clear _ (h.wind _ (l.w.pos _) _)

lemma cut_held {X : Ctx Cartridge} {e : X.Emb l.ctx} {s t} (h : l.Holds e s t)
    {g} (hg : Seed.In s t g) :
    z.cut l g ∈ Set.range (put z.W S.ten e) := by
  cases g with
  | axis => exact put_sub _ _ (h.lanes _ hg) _
  | rail => exact put_sub _ _ (h.cars _ hg) _
  | packet => exact put_sub _ _ (h.both hg.1 hg.2) _

def raw : Stage K I C where
  L := Tint (S.pred (z.room l))
  lit g := rev (z.cut l g)

lemma raw_held {X : Ctx Cartridge} {e : X.Emb l.ctx} {s t} (h : l.Holds e s t)
    {x} (hx : (z.raw l).Built s t x) :
    ∃ y, rev (put z.W S.ten e y) = x := by
  induction hx with
  | bot => exact ⟨⊤, by rw [map_top]; rfl⟩
  | top => exact ⟨⊥, by rw [map_bot]; rfl⟩
  | lit hg => obtain ⟨y,hy⟩ := z.cut_held l h hg; exact ⟨_,congrArg rev hy⟩
  | sup _ _ i j =>
    obtain ⟨a,rfl⟩ := i
    obtain ⟨b,rfl⟩ := j
    exact ⟨a ⊓ b,by rw [map_inf]; rfl⟩
  | inf _ _ i j =>
    obtain ⟨a,rfl⟩ := i
    obtain ⟨b,rfl⟩ := j
    exact ⟨a ⊔ b,by rw [map_sup]; rfl⟩

lemma Valid.ground [S.Independent] {z : Reel S K} (h : z.Valid) (l : Line z.σ I C) :
    (z.raw l).Ground l.v where
  zero := tint_zero (A := S.pred (z.room l))
  one := tint_one _ (h.room l)
  rk_rail c p a ha le := by
    change rk (rev (put z.W S.ten (l.car c) (z.rail _ p a))) = _
    rw [tint_wire _ _ (h.room l)]
    exact h.rk_rail (l.v.pos c) p a ha le
  compl_rail c a b ha hb he :=
    rev_compl ((h.compl_rail (l.v.pos c) a b ha hb he).map (put z.W S.ten (l.car c)))
  product {s s' t t'} ds dt _ _ hx hy := by
    obtain ⟨_,_,p,b,d⟩ := l.split s t
    obtain ⟨_,rfl⟩ := z.raw_held l b hx
    obtain ⟨_,rfl⟩ := z.raw_held l d (hy.mono ds.subset_compl_left dt.subset_compl_left)
    exact tint_indep _ p (h.room l) ⟨_,rfl⟩ ⟨_,rfl⟩

open Ctx

lemma dial_congr {X : Ctx Cartridge} {a b} {r s} (u : s = r) (h : b = a)
    (e : (leaf (z.slot r a)).Emb X) (f : (leaf (z.slot s b)).Emb X) (he : ∀ i, e i = f i) (t) :
    put z.W S.ten e (z.dial r a t) = put z.W S.ten f (z.dial s b t) := by
  cases u; cases h; rw [Emb.ext he]

lemma rail_congr {X : Ctx Cartridge} {a b} (h : b = a)
    (e : (leaf a).Emb X) (f : (leaf b).Emb X) (he : ∀ i, e i = f i) (p t) :
    put z.W S.ten e (z.rail a p t) = put z.W S.ten f (z.rail b p t) := by
  cases h; rw [Emb.ext he]

lemma wind_congr {X : Ctx Cartridge} {a b c d} {r s} (u : s = r) (h : b = a) (k : d = c)
    (e : ((leaf c).pair (leaf (z.slot r a))).Emb X)
    (f : ((leaf d).pair (leaf (z.slot s b))).Emb X)
    (he : ∀ i, e i = f i) (A) :
    put z.W S.ten e (z.wind r a (z.film c A)) = put z.W S.ten f (z.wind s b (z.film d A)) := by
  cases u; cases h; cases k; rw [Emb.ext he]

variable [Group K] [BorelSpace K] [IsTopologicalGroup K]
variable {J D : Type} [Finite J] [Finite D]

lemma broad_cut (m : Line z.σ J D) (f : I ↪ J) (g : C ↪ D)
    (hw : ∀ i, m.w (f i) = l.w i) (hv : ∀ c, m.v.label (g c) = l.v.label c)
    (hs : ∀ i, m.shade (f i) = l.shade i) (k) :
    put z.W S.ten (l.broad m f g hw hv hs) (z.cut l k) = z.cut m (k.byPad f g 1) := by
  have pos := l.broad_coords m f g hw hv hs
  cases k with
  | axis i t =>
    simp only [Seed.byPad, Pi.one_apply, TimeGroup.scale_one, one_mul, cut, ← put_trans]
    exact z.dial_congr (hs i) (hw i) _ _ (fun _ => pos (.inl i)) _
  | rail c p a =>
    simp only [Seed.byPad, cut, ← put_trans]
    exact z.rail_congr (hv c) _ _ (fun _ => pos (.inr c)) _ _
  | packet i c A =>
    have r : A.right 1 = A := by ext; simp
    simp only [Seed.byPad, Pi.one_apply, r, cut, ← put_trans]
    refine z.wind_congr (hs i) (hw i) (hv c) _ _ ?_ _
    rintro (_|_)
    · exact pos (.inr c)
    · exact pos (.inl i)

lemma Valid.pad {z : Reel S K} (h : z.Valid) (l : Line z.σ I C) (m : Line z.σ J D)
    (f : I ↪ J) (g : C ↪ D)
    (hw : ∀ i, m.w (f i) = l.w i) (hv : ∀ c, m.v.label (g c) = l.v.label c)
    (hs : ∀ i, m.shade (f i) = l.shade i) :
    (z.raw l).PadScores (z.raw m) f g 1 :=
  let F := revMap (put z.W S.ten (l.broad m f g hw hv hs))
  Stage.Pad.scores ⟨F,
    fun _ => tint_wire _ _ (h.room m) _,fun k => congrArg rev (z.broad_cut l m f g hw hv hs k)⟩

end Reel

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
