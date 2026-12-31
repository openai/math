module
public import OAI.ArithmeticGeometry.Langlands.LAND.Room
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.Seed
import OAI.NumberTheory.Langlands.FreshFlat

/-!
Shifting all clear labels of a room into an independent wire system.
We restrict this to wires of mass one.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Room

open NumberTheory.Langlands
open scoped Ac
open _root_.MeasureTheory Set

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X Y Z : C}
  {A B D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
  {m : S.Label X A} {n : S.Label Y B} {p : S.Label Z D}


open ArithmeticIntersections.Battery
variable {R : Room S}

/-- Event cuts of clear labels. -/
def Named (R : Room S) (p : S.pred X) : Prop :=
  S.mass X = 1 ∧
  ∃ (A : Type) (_ : MeasurableSpace A) (_ : StandardBorelSpace A)
    (m : S.Label X A), R.Clear m ∧ ∃ s, MeasurableSet s ∧ p = m.cell s

theorem Clear.named [StandardBorelSpace A] (h : R.Clear m) (hx : S.mass X = 1) (s) :
    R.Named (m.cell s) := by
  refine ⟨hx, A, _, inferInstance, m, h, ?_⟩
  by_cases hs : MeasurableSet s
  · exact ⟨s, hs, rfl⟩
  · exact ⟨∅, .empty, by rw [m.cell_empty, m.cell_not_meas hs]⟩

theorem Named.zero [S.Complete] {p : S.pred X} {q : S.pred Y}
    (hp : R.Named p) (hq : R.Named q) : S.discrepancy p q = 0 := by
  obtain ⟨_,A,_,_,m,h,s,hs,rfl⟩ := hp
  obtain ⟨_,B,_,_,n,k,t,ht,rfl⟩ := hq
  exact S.discrepancy_eq_zero_iff.mpr (h.rk_rect k.toMem hs ht)

open Meter in
theorem Named.flat [S.Complete] {p : S.pred X} (hp : R.Named p) : S.Semiflat p := by
  refine S.semiflat_of_polar (fun _ ↦ R.Named) ?_ hp.1 hp
  intro Y q hq
  refine ⟨hq.zero hq, ?_⟩
  obtain ⟨hy,A,_,_,m,h,s,hs,rfl⟩ := hq
  have name := (h.pair h).named (by rw [S.mass_tensor, hy, one_mul])
  have j := (h.sep h.toMem).joint
  have l : MeasurableSet (@Prod.fst A A ⁻¹' s) := measurable_fst (β := A) hs
  have r : MeasurableSet (@Prod.snd A A ⁻¹' s) := measurable_snd (α := A) hs
  constructor
  · have u := name ((Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' s))
    rw [pair, cell_inter _ l r, ← j.left.cell_eq hs, ← j.right.cell_eq hs] at u
    exact u
  · have u := name ((Prod.fst ⁻¹' s) ∪ (Prod.snd ⁻¹' s))
    rw [pair, cell_union _ l r, ← j.left.cell_eq hs, ← j.right.cell_eq hs] at u
    exact u

abbrev Names (R : Room S) (X : C) := {p : S.pred X // R.Named p}

def plant (R : Room S) : Planted R.Names where
  toWireSys := S
  seed := Subtype.val

structure Shift (R : Room S) (T : WireSys C) where
  seed {X : C} : R.Names X → T.pred X
  mass (X : C) : T.mass X = S.mass X
  respects : Respects R.plant { toWireSys := T, seed := seed }


theorem shift (up : UpgradeSeeds) [S.Complete]
    {mass : C → ℝ} {marks : Set (Mark C)} (h : S ∈ trials mass marks) (R : Room S) :
    ∃ T ∈ trials mass marks, T.Independent ∧ Nonempty (R.Shift T) := by
  obtain ⟨T,k,i,r⟩ := up C mass marks R.Names R.plant h
    (fun a ↦ a.property.flat) (fun a b ↦ a.property.zero b.property)
  exact ⟨T.toWireSys, k, i, ⟨T.seed, fun X ↦ (k.1 X).trans (h.1 X).symm, r⟩⟩

namespace Shift
variable {T : WireSys C} (σ : R.Shift T)

open Classical in
/-- Extend the shift to all cuts, junk off the named ones. -/
def cut (p : S.pred X) : T.pred X :=
  if h : R.Named p then σ.seed ⟨p,h⟩ else ⊥

variable {p₁ p₂ p₃ p₄ : S.pred X}
theorem rk_cut (h : R.Named p₁) : rk (σ.cut p₁) = rk p₁ := by
  rw [cut, dite_eq_left h]
  exact σ.respects.rank _

theorem bot (h : R.Named (⊥ : S.pred X)) : σ.cut (⊥ : S.pred X) = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [σ.rk_cut h, S.rk_bot, T.rk_bot]


theorem top (h : R.Named (⊤ : S.pred X)) : σ.cut (⊤ : S.pred X) = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [σ.rk_cut h, S.rk_top, T.rk_top, σ.mass]

theorem diamond (a : R.Named p₁) (b : R.Named p₂) (c : R.Named p₃) (d : R.Named p₄)
    (u : p₃ = p₁ ⊓ p₂) (v : p₄ = p₁ ⊔ p₂) :
    σ.cut p₁ ⊓ σ.cut p₂ = σ.cut p₃ ∧ σ.cut p₁ ⊔ σ.cut p₂ = σ.cut p₄ := by
  simp only [cut, dite_eq_left, a, b, c, d]
  exact σ.respects.diamond _ _ _ _ u.symm v.symm

theorem sends {q : S.pred Y} (a : R.Named p₁) (b : R.Named q)
    {f : Mor X Y} (h : S.map f p₁ ≤ q) : T.map f (σ.cut p₁) ≤ σ.cut q := by
  rw [cut, cut, dite_eq_left a, dite_eq_left b]
  exact σ.respects.sends _ _ _ h

/-- A label and its shift, as relation. -/
structure Rel (m : S.Label X A) (m' : T.Label X A) : Prop where
  clear : R.Clear m
  unit : S.mass X = 1
  cell s : m'.cell s = σ.cut (m.cell s)
  measure : m'.measure = m.measure

variable [StandardBorelSpace A] [StandardBorelSpace B]

theorem exists_rel (h : R.Clear m) (hx : S.mass X = 1) :
    ∃ m', σ.Rel m m' := by
  have nm := h.named hx
  have hb := σ.bot (X := X) (by simpa using nm ∅)
  refine ⟨{
    cell := fun s ↦ σ.cut (m.cell s)
    measure := m.measure
    cell_empty := by simpa
    cell_univ := by rw [m.cell_univ]; exact σ.top (by simpa using nm univ)
    cell_inter := fun hs ht ↦
      (σ.diamond (nm _) (nm _) (nm _) (nm _) (m.cell_inter hs ht) (m.cell_union hs ht)).1.symm
    cell_union := fun hs ht ↦
      (σ.diamond (nm _) (nm _) (nm _) (nm _) (m.cell_inter hs ht) (m.cell_union hs ht)).2.symm
    cell_not_meas := fun hs ↦ by rw [m.cell_not_meas hs, hb]
    measure_apply := fun hs ↦ by rw [m.measure_apply hs, σ.rk_cut (nm _), S.rk_bot, T.rk_bot]
  }, h, hx, fun _ ↦ rfl, rfl⟩

variable {σ} {m' : T.Label X A} {n' : T.Label Y B} {k : S.Label X B} {k' : T.Label X B}

omit [StandardBorelSpace A] in
theorem Rel.unique {q : T.Label X A} (r : σ.Rel m m') (s : σ.Rel m q) : m' = q :=
  Meter.ext fun a _ ↦ (r.cell a).trans (s.cell a).symm

omit [StandardBorelSpace A] in
theorem Rel.law (r : σ.Rel m m') : m'.law = m.law := by
  rw [Meter.law, Meter.law, r.measure]

omit [StandardBorelSpace A] [StandardBorelSpace B] in
theorem Rel.read (r : σ.Rel m m') (s : σ.Rel k k') {f} (h : m.Read k f) :
    m'.Read k' f := by
  refine ⟨h.measurable, Meter.ext fun _ hs ↦ ?_⟩
  rw [Meter.cell_map _ hs, r.cell, s.cell, h.cell_eq hs]


theorem Rel.named (r : σ.Rel m m') (s) : R.Named (m.cell s) :=
  r.clear.named r.unit s

theorem Rel.sends (r : σ.Rel m m') (s : σ.Rel n n')
    {f : Mor X Y} {u v} (h : S.map f (m.cell u) ≤ n.cell v) :
    T.map f (m'.cell u) ≤ n'.cell v := by
  rw [r.cell, s.cell]
  exact σ.sends (r.named _) (s.named _) h

variable [S.Complete]

theorem Rel.iso (r : σ.Rel m m') (e : IsoA X Y) : σ.Rel (m.iso e) (m'.iso e) := by
  obtain ⟨q,h⟩ := σ.exists_rel (r.clear.iso e) ((S.mass_iso e).symm.trans r.unit)
  suffices m'.iso e = q by rwa [this]
  refine Meter.ext fun u _ ↦ eq_of_le_of_rk_ge (r.sends h le_rfl) ?_
  change rk (q.cell u) ≤ rk (T.rankIso e (m'.cell u))
  rw [h.cell, σ.rk_cut (h.named _), r.cell, RankHom.rk_apply, σ.rk_cut (r.named _)]
  change rk (S.rankIso e (m.cell u)) ≤ _
  rw [RankHom.rk_apply]; simp

theorem Rel.cyl (r : σ.Rel m m') (hy : S.mass Y = 1) :
    σ.Rel (m.cyl Y) (m'.cyl Y) := by
  obtain ⟨q,h⟩ := σ.exists_rel (r.clear.cyl (hy.symm ▸ zero_lt_one))
    (by rw [S.mass_tensor, hy, r.unit, one_mul])
  suffices m'.cyl Y = q by rwa [this]
  refine Meter.ext fun u _ ↦ ?_
  change T.ten.cyl Y (m'.cell u) = _
  rw [r.cell, h.cell, cut, cut, dite_eq_left (r.named _), dite_eq_left (h.named _)]
  exact σ.respects.cyl _ _ rfl


theorem Rel.lcyl (r : σ.Rel m m') (hy : S.mass Y = 1) :
    σ.Rel (m.lcyl Y) (m'.lcyl Y) := by
  rw [← Meter.iso_braid_cyl, ← Meter.iso_braid_cyl]
  exact (r.cyl hy).iso _

omit [S.Complete] in
/-- Transfer readouts of a joint, when the joint is clear. -/
theorem Rel.joint_read (r : σ.Rel m m') (s : σ.Rel k k')
    {q : S.Label X D} {q' : T.Label X D} (h : σ.Rel q q') (j : m.Joint k)
    (c : R.Clear (m.prod k)) {f} (rd : (m.prod k).Read q f) :
    m'.Joint k' ∧ (m'.prod k').Read q' f := by
  obtain ⟨t,u⟩ := σ.exists_rel c r.unit
  have a := u.read r j.left
  have b := u.read s j.right
  refine ⟨a.joint b, ?_⟩
  have e := (a.prod b).eq t.read_self (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [e]
  exact u.read h rd

theorem Rel.pair_read (r : σ.Rel m m') (s : σ.Rel n n')
    {q : S.Label (X ⊗ₒ Y) D} {q' : T.Label (X ⊗ₒ Y) D}
    (h : σ.Rel q q') {f} (rd : (m.pair n).Read q f) :
    (m'.cyl Y).Joint (n'.lcyl X) ∧ (m'.pair n').Read q' f :=
  (r.cyl s.unit).joint_read (s.lcyl r.unit) h (r.clear.sep s.clear.toMem).joint
    (r.clear.pair s.clear) rd

end Shift

/-- Postcompose with an embedding of wire systems. -/
def Shift.post {T U : WireSys C} (σ : R.Shift T) (f : T.Emb U) : R.Shift U where
  seed i := f (σ.seed i)
  mass X := (f.mass_eq X).symm.trans (σ.mass X)
  respects := σ.respects.trans {
    rank _ := f.rk_app _
    diamond _ _ _ _ a b := ⟨(f.app_inf _ _).symm.trans (congrArg f.app a),
      (f.app_sup _ _).symm.trans (congrArg f.app b)⟩
    sends _ _ _ h := (f.app_map _ _).ge.trans ((f.rankHom _).monotone h)
    cyl _ _ h := (f.app_cyl _ _).symm.trans (congrArg f.app h)
    lcyl _ _ h := (f.app_lcyl _ _).symm.trans (congrArg f.app h)
  }

end OAI.ArithmeticGeometry.Langlands.LAND.Room
