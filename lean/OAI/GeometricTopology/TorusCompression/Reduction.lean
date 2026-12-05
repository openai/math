module

public import OAI.GeometricTopology.TorusCompression.AngleMarks

namespace OAI

@[expose] public section

/-!
Finite partitions control the angular oscillation of iterated torus replacements.
-/
namespace GeometricTopology.TorusCompression
open Function Set Filter Topology TopologicalSpace Metric TorusSubdivision TorusEmbedding InvarianceOfDomain _root_.OAI.GeometricTopology.Shrinking
open scoped TorusSubdivision InvarianceOfDomain.Point
set_option autoImplicit false
noncomputable section

variable {M : Type*} [PseudoMetricSpace M] {a b x y ε δ : ℝ} {f g : ℝ → M}

def oscillatingProfile (a b s : ℝ) := a+ (2*(b-a)) * min s (1-s)
def ascendingParameter (a b x : ℝ) := (x-a)/(2*(b-a))
def descendingParameter (a b x : ℝ) := 1-ascendingParameter a b x
variable (h : a<b)
include h
theorem strictMono_ascendingParameter : StrictMono (ascendingParameter a b) := fun x y k => by unfold ascendingParameter; gcongr
theorem strictAnti_descendingParameter : StrictAnti (descendingParameter a b) := fun _ _ k => sub_lt_sub_left (strictMono_ascendingParameter h k) 1
omit h in
theorem first : ascendingParameter a b a = 0 := by simp [ascendingParameter]
theorem last : ascendingParameter a b b = 2⁻¹ := by unfold ascendingParameter; field_simp; rw [div_self (by linarith)]
lemma increasing_branch {c d : ℝ} (p : a ≤ c) (q : d ≤ b) : ∀ x ∈ Icc (ascendingParameter a b c)
    (ascendingParameter a b d),
    x ∈ EmbeddedArc.parameterInterval ∧ oscillatingProfile a b x ∈ Icc c d := by
 intro x k; have i : 0 ≤ x := first (a := a) (b := b) ▸ le_trans ((strictMono_ascendingParameter h).monotone p) k.1
 have e : x ≤ 2⁻¹ := last h ▸ k.2.trans ((strictMono_ascendingParameter h).monotone q)
 refine ⟨⟨i, by linarith⟩,?_⟩; obtain ⟨l, m⟩ := k
 unfold oscillatingProfile; rw [min_eq_left (by linarith)]
 replace l := (div_le_iff₀ (by linarith : 0 < 2*(b-a))).1 (show ascendingParameter a b c ≤ _ from l)
 replace m := (le_div_iff₀ (by linarith : 0 < 2*(b-a))).1 (show _ ≤ ascendingParameter a b d from m)
 constructor <;> nlinarith
lemma decreasing_branch {c d : ℝ} (p : a ≤ c) (q : d ≤ b) : ∀ x ∈ Icc
    (descendingParameter a b d) (descendingParameter a b c),
    x ∈ EmbeddedArc.parameterInterval ∧ oscillatingProfile a b x ∈ Icc c d := by
 rintro x ⟨l, m⟩; unfold descendingParameter at l m
 obtain ⟨⟨i, e⟩, f⟩ := increasing_branch h p q (1-x) ⟨by linarith, by linarith⟩
 exact ⟨⟨by linarith, by linarith⟩, (by simpa [oscillatingProfile, min_comm] using f)⟩
lemma upper_arc {x} (_q : x ≤ b) : ∀ z ∈ Icc (ascendingParameter a b x) (descendingParameter a b x),
    z ∈ Icc (ascendingParameter a b x) (ascendingParameter a b b) ∨ z ∈ Icc (descendingParameter a b b) (descendingParameter a b x) := by
 have H : ascendingParameter a b b = descendingParameter a b b := by unfold descendingParameter; rw [last h]; norm_num
 intro z e; exact (le_total z (ascendingParameter a b b)).imp (fun z' => ⟨e.1, z'⟩) (fun z' => ⟨H ▸ z', e.2⟩)
theorem mem_radius_interval {x} (t : x ∈ EmbeddedArc.parameterInterval) :
    oscillatingProfile a b x ∈ Icc a b := by
 obtain ⟨j, k⟩ := t; refine (upper_arc h (x := a) h.le _ (by rw [descendingParameter, first (a := a) (b := b)]; simp [j, k])).elim
   (fun v => (increasing_branch h le_rfl le_rfl _ v).2) (fun v => (decreasing_branch h le_rfl le_rfl _ v).2)
omit h in
lemma lower_arc {x} (_q : x ≤ b) : ∀ z ∈ Icc (descendingParameter a b x) (ascendingParameter a b x+1),
    z ∈ Icc (descendingParameter a b x) (descendingParameter a b a) ∨ z-1 ∈ Icc (ascendingParameter a b a) (ascendingParameter a b x) := by
 rintro z ⟨u, v⟩; rw [show descendingParameter a b a = 1 from (by rw [descendingParameter, first (a := a) (b := b), sub_zero]), first (a := a) (b := b)]; rcases le_total z 1 with H|H
 · exact Or.inl ⟨u, H⟩
 exact Or.inr ⟨by linarith, by linarith⟩

/-- Split into two paths at marked points. One applies this to **each** half,
an operation reducing the total number of marks so some finite depth works. -/
theorem SmallPartition.mirror_fold {n} (u : SmallPartition f ε (n+2) a b) (v : Periodic g 1)
    (w : ∀ l r, SmallOscillation f ε l r → ∀ x ∈ EmbeddedArc.parameterInterval,∀ y ∈ EmbeddedArc.parameterInterval, oscillatingProfile a b x ∈ Icc l r → oscillatingProfile a b y ∈ Icc l r → dist (g x) (g y) ≤ δ) :
    ∃ c, SmallPartition g δ ((n+1)+(n+1)) c (c+1) := by
 obtain ⟨x, s, p⟩ := (show SmallPartition f ε (1+(n+1)) a b by convert u using 1; omega).split
 obtain ⟨y, U, t⟩ := p.split (m := n) (n := 1)
 have F := s.lt; have G := U.le; have E := t.lt
 have S := first (a := a) (b := b); have B := last h
 have J l r (d : SmallOscillation f ε l r) (K : ℝ → Prop) (L : ∀ z, K z → z ∈ EmbeddedArc.parameterInterval ∧ oscillatingProfile a b z ∈ Icc l r) := fun x hx y hy => w l r d x (L x hx).1 y (L y hy).1 (L x hx).2 (L y hy).2
 have p1 : SmallPartition g δ n (ascendingParameter a b x) (ascendingParameter a b y) := SmallPartition.monotone_reparam (strictMono_ascendingParameter h) U
   (fun l r z _ m u => J l r u _ (increasing_branch h (le_trans F.le z) (m.trans E.le)))
 have p2 : SmallPartition g δ n (descendingParameter a b y) (descendingParameter a b x) := SmallPartition.antitone_reparam (strictAnti_descendingParameter h) U
   (fun l r z _ m u => J l r u _ (decreasing_branch h (le_trans F.le z) (m.trans E.le)))
 have T := strictMono_ascendingParameter h E; have W := strictMono_ascendingParameter h F
 let C := (Icc (descendingParameter a b x) (ascendingParameter a b x+1))
 have w0 : ∀ z ∈ C,∃ t ∈ EmbeddedArc.parameterInterval, g t = g z ∧ oscillatingProfile a b t ∈ Icc a x := fun z k => by
   rcases lower_arc (G.trans E.le) z k with u|u
   · have U := decreasing_branch h (a := a) le_rfl (G.trans E.le) z u; exact ⟨_, U.1, rfl, U.2⟩
   have U := increasing_branch h le_rfl (G.trans E.le) (z-1) u; exact ⟨_, U.1, v.sub_eq z, U.2⟩
 have p3 : SmallPartition g δ 1 (ascendingParameter a b y) (descendingParameter a b y) := .put (by unfold descendingParameter; linarith) (J _ _ t.smallOscillation_of_one _
    (fun x e => (upper_arc h E.le x e).elim (increasing_branch h (F.le.trans G) le_rfl x) (decreasing_branch h (F.le.trans G) le_rfl x))) (.nil _)
 have p4 : SmallOscillation g δ (descendingParameter a b x) (ascendingParameter a b x+1) := fun u m v n => by
   obtain ⟨l, r, z, k⟩ := w0 u m; obtain ⟨L, R, Z, K⟩ := w0 v n
   rw [← z,← Z]; exact w _ _ s.smallOscillation_of_one _ r _ R k K
 have p4':= SmallPartition.put (by unfold descendingParameter; linarith) p4 (.nil _) -- binder
 exact ⟨_, (show n+1+n+1 = n+1+(n+1) by omega) ▸ (((p1.append p3).append p2).append p4')⟩
end
end GeometricTopology.TorusCompression

end

end OAI
