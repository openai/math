module

public import OAI.NumberTheory.BSD.RADCOM.C09.Center.Fan
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Exhaust
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Moments

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky.Tangent

open Filter
open scoped Classical Topology

variable {G : QGroup} {a : ℕ} {ι : Type} [Fintype ι]
variable {S : Sky G a} [S.BaseLaw] {B : Edges ι Packet} {r : ι → ℕ}
variable (T : Tangent S B r)

lemma chain {R : Profile G → Profile G → Prop}
    (hrefl : ∀ P, R P P) (ht : ∀ P Q U, R P Q → R Q U → R P U)
    {W δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ P Q, S.regular P → S.regular Q → P ≤ Q → Q.mass < W →
      ∀ z, (Q-P).ThinAt z δ → R P Q)
    {P Q} (hp : S.regular P) (hq : S.regular Q) (hle : P ≤ Q) (hw : Q.mass < W) :
    R P Q := by
  obtain ⟨n,g,rfl,rfl,h⟩ := Basic.chain hp hq hle hδ
  have hg (j) (hj : j ≤ n) : S.regular (g j) ∧ R (g j) (g n) ∧ g j ≤ g n := by
    induction hj using Nat.decreasingInduction with
    | self => exact ⟨hq,hrefl _,le_rfl⟩
    | @of_succ j hj ih =>
      obtain ⟨hj',hr,z,hz⟩ := h j hj
      exact ⟨hr, ht _ _ _ (hs _ _ hr ih.1 hj'
        (lt_of_le_of_lt (Profile.mass_mono ih.2.2) hw) z hz) ih.2.1, hj'.trans ih.2.2⟩
  exact (hg 0 (Nat.zero_le n)).2.1

lemma rect (G : QGroup) (p : Packet) (m : ℕ) :
    ∃ δ > 0, ∀ z : Z G, ∀ F : Profile G, F.ThinAt z δ →
      (p.profile G).Rect (((star (p.shrink m)).rt z).profile G) F := by
  obtain ⟨δ,hδ,h⟩ := ((star p).shrink_compactlyBelow G m).thin_rect (Packet.lsc_profile G _)
  exact ⟨δ,hδ,fun _ _ hf => by simpa [Packet.star_shrink] using (h hf).rev⟩

def cut (p : ι → Packet) (m : ℕ) := fun j => (p j).shrink m

lemma rect_all (G : QGroup) (p : ι → Packet) (m : ℕ) :
    ∃ δ > 0, ∀ z : Z G, ∀ F : Profile G, F.ThinAt z δ → ∀ j,
      ((p j).profile G).Rect (((star (cut p m j)).rt z).profile G) F := by
  choose d hd hr using fun j => rect G (p j) m
  have hu : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j, δ < d j :=
    eventually_all.mpr fun j => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hd j))
  obtain ⟨δ,hδ,h⟩ := (eventually_mem_nhdsWithin.and hu).exists
  exact ⟨δ,hδ,fun _ _ hf j => hr j _ _ (hf.mono (h j).le)⟩

@[expose] public def profiles (G : QGroup) (p : ι → Packet) := fun j => (p j).profile G

variable (i : ι) (p : ι → Packet) (b : ι → ℝ) {W : ℝ}

def row (P : Profile G) := Function.update (profiles G p) i P

lemma jump_shrink (hr : r.Injective)
    {P Q} (hp : S.regular P) (hq : S.regular Q) (hle : P ≤ Q) (hw : Q.mass < W)
    (m : ℕ) :
    (fun n => T.phi W b (row i p Q) n - T.phi W b (row i p P) n) ≤ᵃ[atTop]
      (fun _ => T.fanRate i (cut p m) b (profileM Q - profileM P) +
        (S.price W Q - S.price W P) * T.diagFee i) := by
  obtain ⟨δ,hδ,hrect⟩ := rect_all G p m
  let L := T.fanRate i (cut p m) b
  let f U := T.phi W b (row i p U)
  let R P Q := (fun n => f Q n - f P n) ≤ᵃ[atTop]
      (fun _ => L (profileM Q - profileM P) +
        (S.price W Q - S.price W P) * T.diagFee i)
  refine chain (R := R) ?_ ?_ (half_pos hδ) ?_ hp hq hle hw
  · intro P; simp only [R,sub_self,map_zero,zero_mul,add_zero]; exact ALE.rfl
  · intro P Q U h h'
    unfold R at *
    refine (h'.add h).mono_sub' (fun n => ?_)
    simp only [map_sub]
    exact le_of_eq (by ring)
  · intro P Q hp hq hle hw z hz
    unfold R
    rw [show profileM Q - profileM P = profileM (Q-P) from by
      rw [sub_eq_iff_eq_add, ← profileM_add, tsub_add_cancel_of_le hle]]
    refine transfer _ _ {y | (Q-P).ThinAt y δ} ⟨z,hz.mono (by linarith)⟩ ?_ ?_
    · intro y hy
      have hy' : 0 < (Q-P) y := lt_of_le_of_ne' ((Q-P).nonneg y) hy
      exact ⟨fun x => (hz.le x).trans (by linarith),
        fun {x} hx => (dist_triangle_right x y z).trans
          (by linarith [hz.dist_le hx,hz.dist_le hy'])⟩
    · intro y hy
      have hrow : ∀ j, S.regular (row i p P j) := by
        intro j; by_cases hj : j = i
        · simpa [row,hj]
        · simpa [row,hj,profiles] using Basic.regular_profile (S := S) (p j)
      have hinc : ∀ j, j ≠ i →
          (row i p P j).Rect ((spokes i (cut p m) y i j).profile G)
            (row i p Q i - row i p P i) := by
        intro j hj; simpa [row,hj,profiles,spokes] using hrect y _ hy j
      unfold L
      rw [T.fanRate_point _ _ _ hr, Profile.mass_sub hle]
      simpa [row,f] using T.layer (spokes i (cut p m) y) i (erase_fan ..) b
        (row i p P) (row i p Q) hrow (by simpa [row])
        (by intro j hj; simp [row,hj]) (by simpa [row]) hinc
        (W := W) (by simpa [row])

@[expose] public def phiP (W : ℝ) (b : ι → ℝ) (p : ι → Packet) :=
  T.phi W b (profiles G p)

@[expose] public def pr (S : Sky G a) (W : ℝ) (p : Packet) := S.price W (p.profile G)

/-- Effect of adding one packet. -/
public lemma jump (hr : r.Injective)
    (q : ι → Packet) (u : Packet) (hi : q i = p i + u) (hj : ∀ j, j ≠ i → q j = p j)
    (hw : (q i).mass < W) :
    (fun n => T.phiP W b q n - T.phiP W b p n) ≤ᵃ[atTop]
      (fun _ => T.fanRate i p b (packetM u) + (pr S W (q i) - pr S W (p i)) * T.diagFee i) := by
  have hle : (p i).profile G ≤ (q i).profile G := by
    rw [hi, Packet.profile_add]; exact le_self_add
  have hf := Basic.full' (S := S)
  have hw' : ((q i).profile G).mass < W := by
    rwa [Packet.mass_profile _ hf]
  have hp : row i p ((p i).profile G) = profiles G p := by
    funext j; by_cases h : j = i <;> simp [row,h,profiles]
  have hq : row i p ((q i).profile G) = profiles G q := by
    funext j; by_cases h : j = i
    · simp [row,h,profiles]
    · simp [row,h,profiles,hj j h]
  have hm : profileM ((q i).profile G) - profileM ((p i).profile G) = packetM u := by
    rw [hi, Packet.profile_add, profileM_add, add_sub_cancel_left, profileM_profile _ hf]
  apply ALE.of_eps
  intro ε hε
  obtain ⟨m, hm'⟩ :=
    ((T.lim_fanRate i p b (packetM u)).eventually_lt_const (lt_add_of_pos_right _ hε)).exists
  have hs := T.jump_shrink i p b hr (Basic.regular_profile _) (Basic.regular_profile _) hle hw' m
  rw [hp,hq,hm] at hs
  refine hs.trans (ALE.const ?_)
  rw [add_right_comm _ _ ε]
  exact add_le_add_left hm'.le _

end OAI.NumberTheory.BSD.RADCOM.C09.Sky.Tangent
