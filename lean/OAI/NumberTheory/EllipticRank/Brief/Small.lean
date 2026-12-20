module
public import OAI.NumberTheory.EllipticRank.Brief.Tactic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

variable {b : Budget} {X : Obj.{u}} {Y : Obj.{v}}

namespace Brief

theorem pick (hX : Brief b X) {p : IPred X} (hp : Brief b p) (h : ∃ x, x ∈ p) :
    ∃ x, Brief b x ∧ x ∈ p :=
  ⟨★(Classical.choose h), by brief, ★(Classical.choose_spec h)⟩

/-- Recover Brief preimages. -/
theorem pullback (hX : Brief b X) {f : X ⟶ᵢ Y} (hf : Brief b f)
    {y : Y} (hy : Brief b y) (h : ∃ x, f x = y) :
    ∃ x, Brief b x ∧ f x = y :=
  ⟨★(Classical.choose h), by brief, ★(Classical.choose_spec h)⟩

theorem of_injective (hX : Brief b X) {f : X ⟶ᵢ Y} (hf : Brief b f)
    (hi : Function.Injective f)
    {x : X} (h : Brief b (f x)) : Brief b x := by
  obtain ⟨z,hz,e⟩ := hX.pullback hf h ⟨_,rfl⟩
  rwa [← hi e]

def address' (α : Type u) [Finite α] (x : α) : ℕ :=
  (Finite.equivFin α x).val

/-- Coding by naturals. -/
@[internal] def address (X : Obj.{u}) [f : HFinite X] : X ⟶ᵢ ℕˢ := ★(@address' X f)

theorem address_injective (X : Obj.{u}) [HFinite X] : Function.Injective (address X) := by
  unfold Function.Injective
  standardize
  exact fun _ _ h => (Finite.equivFin X).injective (Fin.ext h)

/-- All elements of a finite type with moderate log-cardinality are Brief. -/
theorem small (hX : Brief b X) [HFinite X] (h : b.q.Mod (hlog (hcard X))) (x : X) :
    Brief b x := by
  apply hX.of_injective _ (address_injective X)
  · exact of_small (Budget.small_lt h (by standardize; exact (Finite.equivFin X x).isLt))
  brief

theorem of_sub (hX : Brief b X) {p : IPred X} (hp : Brief b p)
    [HFinite (ISub p)] (h : b.q.Mod (hlog (hcard (ISub p))))
    {x : X} (hx : x ∈ p) : Brief b x := by
  obtain ⟨y,rfl⟩ : ∃ y : ISub p, x = ival y := by standardize with hx; exact ⟨⟨_,hx⟩,rfl⟩
  brief [small (by brief) h y]

end Brief

namespace Budget

def insert (b : Budget) (n : ℕˢ) : Budget :=
  ⟨★[s := b.seed](s.pair n), b.q⟩

@[brief] theorem le_insert (b : Budget) (n : ℕˢ) : b ≤ b.insert n := by
  let z := (b.insert n).seed
  have hz : Brief (b.insert n) z := by brief
  have eq : b.seed = ★(z.unpair.1) := by
    dsimp [z,insert]; standardize; simp
  exact ⟨le_rfl, eq ▸ (by brief : Brief (b.insert n) ★(z.unpair.1))⟩

theorem brief_insert (b : Budget) (n : ℕˢ) : Brief (b.insert n) n := by
  convert (show Brief (b.insert n) ★[z := (b.insert n).seed](z.unpair.2) from by brief) using 1
  dsimp [insert]; standardize; simp

/-- Extend budget by an element of a (possibly large) finite type. -/
theorem extend (hX : Brief b X) [HFinite X] (x : X) :
    ∃ c, b ≤ c ∧ c.q = b.q ∧ Brief c x :=
  ⟨b.insert (Brief.address X x), le_insert .., rfl,
    Brief.of_injective (by brief) (by brief) (Brief.address_injective X) (brief_insert ..)⟩

/-- Change scale. -/
theorem rescale (b : Budget) {q : Scale} (h : b.q ≤ q) : b ≤ { b with q } :=
  ⟨h,(brief_seed {b with q})⟩

end Budget
