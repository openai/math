module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Reservations

/-!
Moving an anchor offset after shifting to one inn.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

open _root_.Filter _root_.Topology LatticeModifications Anchor Set

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

def Fits (x y : Anchor.Plaque S) (t : Offset S.n F) :=
  MapsTo (t * ·) (x : Set (Offset S.n F)) (y : Set (Offset S.n F))

lemma Fits.stay (x : Anchor.Plaque S) : Fits x x 1 := fun _ h => by simpa only [one_mul] using h

lemma Fits.nhds (x y : Anchor.Plaque S)
    (h : closure (x : Set (Offset S.n F)) ⊆ interior (y : Set (Offset S.n F))) :
    ∀ᶠ t in 𝓝 (1 : Offset S.n F), Fits x y t := by
  have e : ∀ᶠ t in 𝓝 (1 : Offset S.n F), ∀ u ∈ closure x.carrier, t * u ∈ y := by
    apply x.property.compact.eventually_forall_of_forall_eventually
    intro u hu
    apply (continuous_mul.tendsto (1,u)).eventually
    rw [show (1,u).1 * (1,u).2 = u from one_mul _]
    exact mem_interior_iff_mem_nhds.mp (h hu)
  exact e.mono fun _ a _ hu => a _ (subset_closure hu)

def leanIn (b : Blot S) (v : S.clock.Panel → ℝ)
    (m : Anchor.Plaque S) (t : Offset S.n F) : Blot S :=
  ⟨v,m,b.addr t⟩

variable {b : Blot S} {v : S.clock.Panel → ℝ}
  {m : Anchor.Plaque S} {t : Offset S.n F}

lemma addr_lean (u : Offset S.n F) :
    (leanIn b v m t).addr u = b.addr (t*u) := by
  simp [Blot.addr,leanIn,mul_smul]

lemma trace_lean (h : Fits m b.mask t) :
    (leanIn b v m t).trace ⊆ b.trace := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨_,h hu,(addr_lean u).symm⟩

lemma trace_stay : (leanIn b v b.mask 1).trace = b.trace := by
  change (leanIn _ _ _ _).addr '' _ = b.addr '' _
  rw [show (leanIn b v b.mask 1).addr = b.addr from funext fun _ => by rw [addr_lean,one_mul]]
  rfl

lemma reads_lean {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {x : l.RootDay a} (r : b.Reads x) (h : Fits m b.mask t) :
    (leanIn b v m t).Reads x := by
  let := l.action
  rintro ⟨u,k⟩ ⟨hu,hk⟩ ⟨w,z⟩ ⟨hw,hz⟩ e
  have hc := MapsTo.closure h (continuous_const.mul continuous_id)
  suffices f : (t*u,k) = (t*w,z) by
    simpa using f
  apply r <;> [exact ⟨hc hu,hk⟩; exact ⟨hc hw,hz⟩; skip]
  change l.geometry.blur (_ • b.addr (t*u)) _ =
    l.geometry.blur (_ • b.addr (t*w)) _
  rw [← addr_lean (v := v) (m := m), ← addr_lean (v := v) (m := m)]
  exact e



end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret
