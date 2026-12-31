module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Stores
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Album
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Market

/-!
# Clipping geometry

Assemble growth on new flat vertices. Controlling spare stock using a
common flat drawer is important since we cannot assume a uniform spare
quota from the row vertex predicates. We also descend a reserve request
to the rows, using a lane assembled from the rows to ensure growth there.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open Filter LatticeModifications PIT Supply Cart

variable {I J : Type} {S : I → Type} {U : UFrame I}
  {M : Machine J} {p : ∀ i, S i → J}
  {D : Clippings U M p}

theorem legal (h : D.Valid) {a b} {f : Shoot M a b} (α β : I → Col → ℚ)
    (e : ∀ᶠ i in U.f, (D.row i).Legal (f.retake (p i) (α i) (β i))) :
    D.flat.Legal f := by
  constructor
  · exact (h.ae _).mpr (e.mono fun _ v => v.width)
  · refine (h.ae _).mpr ?_
    filter_upwards [e,h.year] with i v y
    have := v.supports
    rw [y.region] at this
    exact this
  · refine (h.ae _).mpr ?_
    filter_upwards [e,h.year] with i v y
    have := v.accepts
    rw [y.guard] at this
    exact this

theorem grown (h : D.Valid)
    {x z : Aglet J} {α} (gx : Grown D.flat x) (ex : D.Eligible (x.root M) α)
    (ez : D.Eligible (z.root M) α) (eq : x.width = z.width)
    (sp : Spare D.flat.st.U z.w) : Grown D.flat z := by
  have E : ∀ᶠ i in U.f,
      Usage (D.row i).st.U (D.flat.st.K ∘ p i) D.flat.st.F
          (D.flat.roles ∘ p i) (z.w ∘ p i) ∧
      HasWidth (D.row i).st.U D.flat.st.F (z.w ∘ p i) (α i) := by
    filter_upwards [ez,h.year] with i ei y
    rw [← y.kit, ← y.roles, ← y.face]
    exact ⟨ei.usage,ei.width⟩
  apply ripe
  · exact {
      valid := (h.ae _).mpr (E.mono fun _ i => i.1.valid)
      fits := (h.ae _).mpr (E.mono fun _ i => i.1.fits)
      regular := (h.ae _).mpr (E.mono fun _ i => i.1.regular)
      roles := (h.ae _).mpr (E.mono fun _ i => i.1.roles)
      spare := sp
    }
  · rw [← eq]
    refine ⟨gx.width.supports,(h.ae _).mpr (E.mono fun _ i => i.2.current),?_,?_⟩
    · apply (h.ae _).mpr
      filter_upwards [E,h.le gx ex] with i e ei
      exact e.2.le.mono fun _ v => ei.trans v
    intro s hs
    change ∀ᶠ j in D.flat.st.U.f, _ ∈ _
    apply (h.ae _).mpr
    filter_upwards [E,(h.tendsto gx ex).eventually (eventually_eventually_nhds.mpr hs)] with i e v
    exact e.2.tendsto.eventually v

private theorem pocket (h : D.Valid) {l b} (e : Pocket D.flat.st.U l b) :
    ∀ᶠ i in U.f, Pocket (D.row i).st.U (l ∘ p i) (b ∘ p i) :=
  e.elim fun f hf => ((h.ae _).mp hf.2).mono fun _ i => ⟨f,hf.1,i⟩

private theorem reserveRow (h : D.Valid) {x y : Aglet J} {l b j} (e : Reserve D.flat x y l b j)
    (rows : ∀ᶠ i in U.f, Growing (D.row i).st.U (l ∘ p i))
    (gate : ∀ᶠ i in U.f, (D.row i).st.batch ≤ D.flat.st.batch) :
    ∀ᶠ i in U.f, ∀ r s, Reserve (D.row i)
      ⟨x.w ∘ p i,r⟩ ⟨y.w ∘ p i,s⟩ (l ∘ p i) (b ∘ p i) (j ∘ p i) := by
  filter_upwards [h.year,rows,gate,(h.ae _).mp e.gate,(h.ae _).mp e.drawer.lane,
    pocket h e.drawer.batch,pocket h e.drawer.role,(h.ae _).mp e.drawer.mem,
    (h.ae _).mp e.left,(h.ae _).mp e.right] with i yi g G eq a b j m l r r' s'
  refine ⟨g,eq.mono fun _ v => G.trans v, ?_,?_,?_⟩
  · rw [yi.kit, yi.face, yi.roles]
    exact ⟨a,b,j,m⟩
  · rw [yi.kit]; exact l
  · rw [yi.kit]; exact r

private theorem leading (h : D.Valid) {l}
    (e : ∀ᶠ i in U.f, Leading (D.row i).st.U (D.row i).st.K (D.row i).st.F (l ∘ p i)) :
    Leading D.flat.st.U D.flat.st.K D.flat.st.F l := by
  constructor
  · intro s hs
    exact (h.ae _).mpr (e.mono fun _ v => v.1 hs)
  · apply (h.ae _).mpr
    filter_upwards [h.year,e] with i y g
    rw [y.kit, y.face] at g
    exact g.2

theorem chooseOften {I : Type} {F : Filter I} {V : I → Type}
    [∀ i, Nonempty (V i)] {P : ∀ i, V i → Prop}
    (e : ∀ᶠ i in F, ∃ v, P i v) :
    ∃ v : ∀ i, V i, ∀ᶠ i in F, P i (v i) :=
  ⟨fun i => Classical.epsilon (P i),e.mono fun _ h => Classical.epsilon_spec h⟩

variable {L : Type} {M' : Machine (Σ _ : I, L)}
  {X : Clippings U M' (fun i => Sigma.mk i)}

theorem exists_photo (h : X.Valid) (flat : Supplied X.flat)
    (rows : ∀ᶠ i in U.f, Supplied (X.row i))
    (gate : ∀ᶠ i in U.f, (X.row i).st.batch ≤ X.flat.st.batch)
    {x y} (gx : Grown X.flat x) (gy : Grown X.flat y) (α β : I → Col → ℚ) :
    ∃ l b j, Reserve X.flat x y l b j ∧ ∀ᶠ i in U.f,
      Reserve (X.row i) (select x i (α i)) (select y i (β i))
        (fun s => l ⟨i,s⟩) (fun s => b ⟨i,s⟩) (fun s => j ⟨i,s⟩) := by
  obtain ⟨l,g⟩ := chooseOften (rows.mono fun _ r => r.leading)
  have E := leading h (l := fun s => l s.1 s.2) g
  obtain ⟨b,j,r⟩ := exists_reserve E flat.role gx gy
  exact ⟨_,b,j,r,(reserveRow h r (g.mono fun _ v => v.1) gate).mono fun _ v => v ..⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
