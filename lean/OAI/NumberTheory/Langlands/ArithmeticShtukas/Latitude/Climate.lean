module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Token
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Balmy

/-!
# Weather on faces

To cover high clearance, apply Balmy at all colors of the twin faces.
`Mild D G fc` is this condition.
`Lush` is the additional Fertile on an axis with a paid ray.
Both persist through trajectories, so we can rely on them both at
a limiting site and along actual sites.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude

open LatticeModifications Clearance Supply Filter Topology

variable {Leg : Type}
variable {c : ClockData Leg} {D : Domain c}

def Mild (D : Domain c) (G : Face) (fc : Col → c.Color) : Prop :=
  ∀ a ∈ G, Balmy D (fc a)

abbrev Lush (D : Domain c) (G : Face) (fc : Col → c.Color) (h : G → ℚ) : Prop :=
  Fertile D (fun i => fc i.val) h

variable {G H : Face} {fc fc' : Col → c.Color} {h : G → ℚ}

namespace Mild

lemma mono (b : Mild D G fc) (s : H ⊆ G) : Mild D H fc :=
  fun _ ha => b _ (s ha)

lemma union (b : Mild D G fc) (b' : Mild D H fc) : Mild D (G ∪ H) fc :=
  fun a ha => (Finset.mem_union.mp ha).elim (b a) (b' a)

lemma mem (b : Mild D G fc) : ∀ a ∈ G, fc a ∈ D.K :=
  fun _ ha => (b _ ha).mem

lemma speed (b : Mild D G fc) {a} (ha : a ∈ G) (i) : D.σ ≤ c.speed (fc a) i :=
  ((b _ ha).lower i).le

lemma congr (b : Mild D G fc) (e : ∀ a ∈ G, fc' a = fc a) : Mild D G fc' :=
  fun a ha => (e a ha).symm ▸ b a ha

end Mild

lemma Lush.congr (b : Lush D G fc h) (e : ∀ a ∈ G, fc' a = fc a) : Lush D G fc' h := by
  have r : (fun i : G => fc' i) = (fun i : G => fc i) := funext fun i => e _ i.property
  unfold Lush
  rwa [r]

variable {J : Type*} {l : Filter J} {z : J → Col → c.Color}

lemma Mild.next [Fintype Leg] (b : Mild D G fc)
    (e : ∀ a ∈ G, Tendsto (fun j => z j a) l (𝓝 (fc a))) :
    ∀ᶠ j in l, Mild D G (z j) := by
  have : ∀ᶠ j in l, ∀ i : G, Balmy D (z j i) :=
    eventually_all.mpr fun i => (e _ i.property).eventually (b _ i.property).eventually
  exact this.mono fun _ hb a ha => hb ⟨a,ha⟩

lemma Lush.next (b : Lush D G fc h)
    (e : ∀ a ∈ G, Tendsto (fun j => z j a) l (𝓝 (fc a))) :
    ∀ᶠ j in l, Lush D G (z j) h :=
  Fertile.along (u := fun j i => z j i.val) b (fun i => e _ i.property)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude
