module
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.RankCircuits.Lens.Cell
public import OAI.NumberTheory.RankCircuits.NSA.CapMesh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA.Scale
open Growth

variable (G : Scale)

/-- Mesh for ceilings of nonnegative quantities. -/
def upper (i : MeshIndex) := G.capMesh i + horizonH⁻¹ * G.v

@[legal] theorem legal_upper : Legal G.upper := by unfold upper; legal

theorem choice :
    ∃ f : ℝˢ ⟶ᵢ MeshIndex, ∀ x, 0 ≤ x → x ≤ G.v →
      |G.capMesh (f x) - x| ≤ horizonH⁻¹ * G.v := by
  have h : ∀ x, ∃ i, 0 ≤ x → x ≤ G.v → |G.capMesh i - x| ≤ horizonH⁻¹ * G.v := by
    intro x
    by_cases l : 0 ≤ x ∧ x ≤ G.v
    · obtain ⟨i,h⟩ := approx_meshWeight (x := x / G.v) (by trop) (by rw [div_le_one (by trop)]; trop)
      refine ⟨i,fun _ _ => ?_⟩
      rw [capMesh, show meshWeight i * G.v - x = (meshWeight i - x/G.v) * G.v by
        rw [sub_mul,div_mul_cancel₀ _ (by trop : G.v ≠ 0)], abs_mul,abs_of_pos (by trop : 0 < G.v)]
      exact mul_le_mul_of_nonneg_right h (by trop)

    · obtain ⟨i,_⟩ := approx_meshWeight (x:=0) le_rfl (by trop)
      exact ⟨i,fun a b => (l ⟨a,b⟩).elim⟩
  unfold capMesh meshWeight at *
  standardize with h
  exact Classical.axiomOfChoice h

def roundCap := G.choice.choose

lemma upper_approx {x} (p : 0 ≤ x) (m : x ≤ G.v) :
    x ≤ G.upper (G.roundCap x) ∧ x =ₐ[G.v] G.upper (G.roundCap x) := by
  unfold upper roundCap
  trop [G.choice.choose_spec x p m,G.below]

end OAI.NumberTheory.RankCircuits.NSA.Scale

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth

namespace Params

abbrev SlotCode := MeshIndex ×ᵢ MeshIndex ×ᵢ MeshIndex ×ᵢ MeshIndex

@[internal] def slotCode (z : Params) (s : Slot) : SlotCode :=
  let r := z.G.roundCap
  ipair (r s.a) <| ipair (r s.b) <| ipair (r s.mu) (r s.nu)

variable (z : Params)

lemma representatives :
    ∃ f : SlotCode ⟶ᵢ fixed Stamp, ∀ s, z.Live s → z.Live (f (z.slotCode s)) ∧
      z.slotCode (f (z.slotCode s)) = z.slotCode s := by
  have d : Slot := Classical.ofNonempty
  have e : ∀ i, ∃ t, ∀ s, z.Live s → z.slotCode s = i → z.Live t ∧ z.slotCode t = i := by
    intro i
    by_cases h : ∃ s, z.Live s ∧ z.slotCode s = i
    · obtain ⟨s,h⟩ := h; exact ⟨s,fun _ _ _ => h⟩
    · exact ⟨d,fun s l e => (h ⟨s,l,e⟩).elim⟩

  standardize with e
  choose f hf using e
  exact ⟨f,fun s l => hf _ s l rfl⟩

lemma near_slot {s t} (hs : z.Live s) (ht : z.Live t) (e : z.slotCode s = z.slotCode t) :
    s.a =ₐ[z.G.v] t.a ∧ s.b =ₐ[z.G.v] t.b ∧ s.mu =ₐ[z.G.v] t.mu ∧ s.nu =ₐ[z.G.v] t.nu := by
  have h : z.G.roundCap s.a = z.G.roundCap t.a ∧ z.G.roundCap s.b = z.G.roundCap t.b ∧
      z.G.roundCap s.mu = z.G.roundCap t.mu ∧ z.G.roundCap s.nu = z.G.roundCap t.nu := by
    standardize with e
    simpa only [Prod.mk.injEq] using e
  have get {x y} (e : z.G.roundCap x = z.G.roundCap y) (a : 0 ≤ x) (b : x ≤ z.G.v)
      (c : 0 ≤ y) (d : y ≤ z.G.v) : x =ₐ[z.G.v] y := by
    have h := (z.G.upper_approx a b).2
    rw [e] at h; trop [(z.G.upper_approx c d).2]
  refine ⟨get h.1 ?_ ?_ ?_ ?_,get h.2.1 ?_ ?_ ?_ ?_,
    get h.2.2.1 ?_ ?_ ?_ ?_,get h.2.2.2 ?_ ?_ ?_ ?_⟩ <;> trop

end Params

namespace Plates
open HX Params
variable {p : Bool} (z : Plates p) [ColdPage z] [SectionPage z]
variable {s t : Slot} {x : ℝˢ}

set_option synthInstance.maxSize 4096

lemma ker_trim (hx : z.Width x) (hs : z.Live s) (l : t ≤ s)
    (h : t.mu =ₐ[z.G.v] s.mu) :
    (z.ev t x).ker = (z.ev s x).ker := by
  have inj := ((z.res_surj hs l).bijective (by
    rw [z.dim_X_mass hs,z.dim_X_mass (hs.mono l),
      show z.G.res t.mu = z.G.res s.mu by rtrop [hs.mono l]])).1
  rw [← z.res_ev hs l hx]
  ext a
  rw [Hom.mem_ker,Hom.mem_ker,Hom.comp_apply]
  rw [← (z.res s t).apply_zero]
  exact ⟨fun e => inj e,fun e => by rw [e]⟩

omit [ColdPage z] in
private lemma ker_empty (hs : z.Live s) (h : s.mu =ₐ[z.G.v] (0 : ℝˢ)) :
    (z.ev s x).ker = ⊤ := by
  have e : (⊤ : (z.X s).Sub) = ⊥ := by
    rw [← Obj.Sub.dim_eq_zero,Obj.Sub.dim_top,z.dim_X_mass hs,
      show z.G.res s.mu = 0 by rtrop,mul_zero]
  ext a
  rw [Hom.mem_ker, ← Obj.Sub.mem_bot, ← e]
  simp

private lemma ker_sorted (hs : z.Live s) (ht : z.Live t) (hx : z.Width x)
    (e : z.slotCode s = z.slotCode t) (k : s.t ≤ t.t) :
    (z.ev s x).ker = (z.ev t x).ker := by
  obtain ⟨a,b,m,_⟩ := z.near_slot hs ht e
  let l := max s.a t.a
  let r := min s.b t.b
  have al : s.a =ₐ[z.G.v] l := by unfold l; trop
  have br : s.b =ₐ[z.G.v] r := by unfold r; trop

  rcases lt_or_ge l r with lt|ge
  · have c : s.Cell l r := ⟨le_max_left ..,lt.le,min_le_left ..⟩
    have d : s.trim l r ≤ t := by
      rw [Slot.le_def,HB.subset,s.trim_t]
      change (t.a ≤ (s.trim l r).a ∧ (s.trim l r).b ≤ t.b) ∧ _
      rw [(c.trim lt).1,(c.trim lt).2]
      exact ⟨⟨le_max_right ..,min_le_right ..⟩,k⟩
    have cl : s.Cell s.a l := ⟨le_rfl,c.1,lt.le.trans c.2.2⟩
    have cr : s.Cell r s.b := ⟨c.1.trans lt.le,c.2.2,le_rfl⟩
    have n : (s.trim l r).mu =ₐ[z.G.v] s.mu := by
      rw [c.trim_mu lt,← s.muOn_full]
      trop [cl.mu_le,cr.mu_le,s.muOn_nonneg cl.2.1,s.muOn_nonneg cr.2.1,
        s.muOn_add s.a l r,s.muOn_add s.a r s.b]
    exact (z.ker_trim hx hs (s.trim_le l r) n).symm.trans (z.ker_trim hx ht d (by trop))
  · have n : s.mu =ₐ[z.G.v] (0 : ℝˢ) := by
      have h := s.full.mu_le; rw [s.muOn_full] at h; trop
    rw [z.ker_empty hs n,z.ker_empty ht (by trop)]

lemma ker_same_slot (hs : z.Live s) (ht : z.Live t) (hx : z.Width x)
    (e : z.slotCode s = z.slotCode t) :
    (z.ev s x).ker = (z.ev t x).ker := by
  rcases le_total s.t t.t with k|k
  · exact z.ker_sorted hs ht hx e k
  · exact (z.ker_sorted ht hs hx e.symm k).symm

end Plates
end OAI.NumberTheory.RankCircuits.Square
