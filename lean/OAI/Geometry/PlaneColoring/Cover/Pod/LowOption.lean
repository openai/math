module

public import OAI.Geometry.PlaneColoring.Cover.PostEdges
import OAI.Geometry.PlaneColoring.LocalCoverGeometry

/-!
# The low option and comparisons across pods

Low is chosen so that being near this token implies being near both options
(for post tokens). In type II we can test just the first XOR pattern:
its absence makes choosing E safe, while its presence enables the chamber
inclusion making R safe.
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

open Token

variable {H : Cover} {s t u v : H.Token} {a b : Color} {x y : ℂ} {k l : H.Knot}
variable {P Q : H.Pod} {W : H.Wheel} {S T : H.Shape}

namespace Pod

def Choice (P : H.Pod) (s : H.Token) : Prop := s = P.R ∨ s = P.E

/-- Low fill option. -/
def low (P : H.Pod) : H.Token := by
  classical
  exact if P.typeI = false ∧ (P.xorSet true).Nonempty then P.R else P.E

theorem low_cases (P : H.Pod) : (P.low = P.R ∧ ¬H.Double P.root.x) ∨ P.low = P.E := by
  rw [low]
  split
  case isTrue h =>
    exact .inl ⟨rfl, fun hd => Bool.false_ne_true (h.1.symm.trans (P.double_typeI hd))⟩
  · exact .inr rfl

theorem low_choice (P : H.Pod) : P.Choice P.low :=
  P.low_cases.imp_left And.left

theorem low_typeI (h : P.typeI = true) : P.low = P.E := by simp [low, h]

theorem low_double (hd : H.Double P.root.x) : P.low = P.E :=
  low_typeI (P.double_typeI hd)

namespace Choice

theorem detect (hs : P.Choice s) (ht : P.Choice t) (hn : s.nu u ≠ t.nu u) :
    P.Detect u := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
  · exact (hn rfl).elim
  · exact hn
  · exact hn.symm
  · exact (hn rfl).elim

theorem aa (hs : P.Choice s) (ht : P.Choice t) (hne : s ≠ t)
    (hp : P.Kept) (hd : ¬H.Double P.root.x) : AA s t P.mates := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
  · exact (hne rfl).elim
  · exact AA.intro hp hd
  · exact (AA.intro hp hd).symm
  · exact (hne rfl).elim

variable [H.Shapes] [H.Knots]

theorem color (h : P.Choice s) : s.color = P.fill := by
  rcases h with rfl|rfl
  · exact P.R_color
  · exact P.E_color

theorem firm (h : P.Choice s) : s.Firm := by
  rcases h with rfl|rfl
  · exact P.R_firm
  · exact P.E_firm

theorem erased (h : P.Choice s) (hp : P.Kept) (hn : ¬s.Posted) :
    ∃ Q, P.Twin Q ∧ s = Q.boss := by
  rcases h with rfl|rfl
  · obtain ⟨Q,hq⟩ := P.twin_exists (of_not_not fun hd => hn (P.R_occ hp hd).posted)
    exact ⟨Q,hq,hq.symm.boss.symm⟩
  · exact (hn (P.E_posted hp)).elim

end Choice

variable [H.Shapes] [H.Knots]

theorem low_occ (P : H.Pod) (hp : P.Kept) : ∃ k ∈ P.verts, P.low.Occ k.x := by
  rcases P.low_cases with ⟨e,hd⟩|e
  · rw [e]
    exact ⟨_, P.root_mem, P.R_occ hp hd⟩
  · rw [e]
    exact ⟨_, P.ear_mem false, P.E_occ hp false⟩

theorem low_posted (P : H.Pod) (hp : P.Kept) : P.low.Posted := by
  obtain ⟨_,_,ho⟩ := P.low_occ hp
  exact ho.posted

theorem choice_vertex (P : H.Pod) (hk : k ∈ P.verts) : ∃ s, P.Choice s ∧ s.At k.x P.fill := by
  rw [P.verts_eq] at hk
  rcases hk with (rfl : k = P.root) | ⟨i,rfl⟩
  · exact ⟨_, .inl rfl, P.R_at⟩
  · exact ⟨_, .inr rfl, P.E_at i⟩

/-! ## Monotonicity -/

private theorem xor_inclusion (h : s.At x P.fill) (hx : x ∈ interior (H P.fill))
    (hd : P.Detect s) (hn : P.low.nu s = true) : x ∈ interior P.partner.K := by
  have near {t : H.Token} {y} (hy : t.At y P.fill) (ht : t.nu s = true) :
      dist x y < 1 :=
    lt_of_le_of_ne (near_le (nu_near_symm ht) h.loc hy.loc)
      (H.interior_dist_ne hx hy.region)
  have far {t : H.Token} {y} (hy : t.At y P.fill) (ht : t.nu s ≠ true) :
      1 < dist x y := by
    refine lt_of_le_of_ne (le_of_not_gt fun hlt => ht (nu_near_symm (h.near hy hlt))) ?_
    exact Ne.symm (H.interior_dist_ne hx hy.region)
  rw [low] at hn
  split at hn
  case isTrue hc =>
    apply P.xor_full hc.2
    rw [hc.1]
    have hf : P.E.nu s ≠ true := fun ht => hd (hn.trans ht.symm)
    exact ⟨near P.R_at hn, fun i => far (P.E_at i) hf⟩
  case isFalse hc =>
    have hf : P.R.nu s ≠ true := fun ht => hd (ht.trans hn.symm)
    have hm : x ∈ P.xorSet true := ⟨far P.R_at hf, fun i => near (P.E_at i) hn⟩
    apply P.xor_full ⟨_,hm⟩
    cases ht : P.typeI
    · exact (hc ⟨ht,_,hm⟩).elim
    · exact hm

variable [H.Good] [H.HasParity]

theorem Detect.confined (hd : P.Detect s) (hn : P.low.nu s = true) :
    s.locus ⊆ P.partner.K := by
  intro x hx
  have h : s.At x P.fill := ⟨hx,hd.color⟩
  rw [← P.partner.regular, mem_closure_iff_frequently]
  apply ((H.frequently_interior h.region).and_eventually
    ((P.R_firm.persist h).and ((P.E_firm.persist h).and (P.low_choice.firm.persist h)))).mono
  rintro y ⟨hy,hr,he,hl⟩
  have ha := H.at_tok (H.mem_M.mpr (interior_subset hy))
  exact xor_inclusion ha hy (fun hc => hd ((hr _ ha).symm.trans (hc.trans (he _ ha))))
    ((hl _ ha).trans hn)

theorem Detect.not_posted (hd : P.Detect s) (hn : P.low.nu s = true) : ¬s.Posted := by
  obtain ⟨x,hx⟩ := s.nonempty
  exact fun hs => hs.not_pod P.partner ⟨hx,hd.color.trans P.partner_center.symm⟩ (hd.confined hn hx)

theorem monotone (hs : s.Posted) (hn : P.low.nu s = true) (ht : P.Choice t) :
    t.nu s = true :=
  of_not_not fun hf =>
    (ht.detect P.low_choice (fun e => hf (e.trans hn))).not_posted hn hs

private theorem high_twin (hp : P.Kept) (hs : P.Choice s)
    (hn : Q.low.nu s = true) (ht : Q.Choice t) (hf : t.nu s ≠ true) :
    P.Twin Q.partner := by
  have hd := ht.detect Q.low_choice (show t.nu s ≠ Q.low.nu s by rwa [hn])
  obtain ⟨_,htw,rfl⟩ := hs.erased hp (hd.not_posted hn)
  rwa [hd.boss] at htw

/-- Low-low near implies all four comparisons near. -/
theorem both_near (hp : P.Kept) (hq : Q.Kept) (hn : P.low.nu Q.low = true)
    (hs : P.Choice s) (ht : Q.Choice t) : s.nu t = true := by
  by_contra hf
  have hp' := high_twin hp hs (nu_near_symm (monotone (Q.low_posted hq) hn hs)) ht
    (fun h => hf (nu_near_symm h))
  have hq' := high_twin hq ht
    (nu_near_symm (monotone (P.low_posted hp) (nu_near_symm hn) ht)) hs hf
  -- The twins would agree on both roots.
  exact hp'.ne (Shapes.pod_roots_unique hp'.root hq'.root.symm)

end Pod
end OAI.Geometry.PlaneColoring.Cover
