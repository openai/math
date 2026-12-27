module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Stamp

/-!
# Enumerating the line fibres
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever

open CategoryTheory Plate Common Garden Spray Polar Edge
open scoped Common.Analytic

open Stamp

variable {D L ℓ : ℕ} [Tall D] [Tall L] [Fact ℓ.Prime]
variable {d : D ∣ L} {e : ℓ ∣ L} {N : Label D}

private abbrev Ticket (d : D ∣ L) (ℓ : ℕ) (N : Label D) :=
  Σ i : Link ℓ, Gains d (start i N)

omit [Tall D] [Tall L] [Fact ℓ.Prime] in
private lemma lifted {M : Label L} {i : Link ℓ} :
    redLabel d M = start i N ↔ rim d ℓ M = tag (spoke i) N := by
  rw [rim,start,div_eq_iff_eq_mul]

variable {z : ℂ}

private lemma chart_unique (hz : High z) (N : Label D) (γ δ : Mob)
    (m : tag γ N = tag δ N) (w : mz γ z = mz δ z) :
    γ = δ := by
  have a : tag (δ⁻¹ * γ) N = N := by
    rw [tag_mul,m, ← tag_mul,inv_mul_cancel,tag_one]
  have b : mz (δ⁻¹ * γ : Mob) z = z := by
    change mz ((δ⁻¹ : Mob).val * γ.val) z = z
    rw [mz_mul _ (det_pos _) hz,w,mz_inv_mz δ hz]
  exact (inv_mul_eq_one.mp (Sector.free (Tall.min D) hz b a)).symm

private lemma unique (c : ℓ.Coprime D) (hz : High z) {i i' j : Link ℓ}
    {M : Gains d (start i N)} {M' : Gains d (start i' N)}
    (r : Ready j (redLabel e M.val))
    (r' : Ready j (redLabel e M'.val))
    (w : rootPt here M.val (initial i z) = rootPt here M'.val (initial i' z)) :
    (⟨i,M⟩ : Ticket d ℓ N) = ⟨i',M'⟩ := by
  obtain ⟨γ,m₁,w₁⟩ := rootPt_trans here (initial_pos _ hz) (initial_pos _ hz) w
  rw [← m₁,redLabel_tag,r.tag] at r'
  obtain ⟨δ,p⟩ := send r'
  have f : δ * spoke i = spoke i' := by
    apply chart_unique hz N
    · rw [tag_mul, ← lifted.mp M.prop, ← lifted.mp M'.prop, ← m₁,p.change c]
    · change mz (δ.val * (spoke i).val) z = _
      rw [mz_mul _ (det_pos _) hz, ← initial_eq,p.transform _ (initial_pos _ hz),w₁,initial_eq]
  have ii : i' = i := by
    rw [← dir_box, ← front_spoke, ← front_spoke, align, ← f, mul_inv_cancel_right]
    exact p.right
  subst i'
  have : M = M' := Subtype.ext (down_root_inj d here
    (M.prop.trans M'.prop.symm) (initial_pos _ hz) w)
  cases this; rfl

private lemma reach (c : ℓ.Coprime D) (hz : High z) {j : Link ℓ}
    {M : Label L} {w : ℂ} (hw : High w) (r : Ready j (redLabel e M))
    (eq : rootPt here (rim d ℓ M) (ℓ*w) = rootPt here N z) :
    ∃ i : Link ℓ, ∃ Q : Gains d (start i N),
      Ready j (redLabel e Q.val) ∧ rootPt here Q.val (initial i z) = rootPt here M w := by
  obtain ⟨δ,m₁,w₁⟩ := rootPt_trans here hz (grow hw) eq.symm
  obtain ⟨i,hi,-⟩ := dir_unique (ℓ:=ℓ) (front_ne δ)
  rw [← front_spoke, align] at hi
  obtain ⟨γ,p⟩ := receive hi
  have lift : redLabel d (tag γ M) = start i N := by
    rw [lifted,p.change c,← m₁,← tag_mul,inv_mul_cancel_right]
  have init : initial i z = mz γ w := by
    apply mul_left_cancel₀ (NeZero.ne (ℓ:ℂ))
    rw [initial_eq, ← p.transform _ hw, ← w₁, ← mz_mul _ (det_pos _) hz]
    change _ = mz ↑(spoke i * δ⁻¹ * δ) z
    rw [inv_mul_cancel_right]
  refine ⟨i,⟨_,lift⟩, ?_, ?_⟩
  · dsimp; rw [redLabel_tag,r.tag]; exact p.left
  · rw [init]; exact rootPt_switch _ _ _ hw

variable {C : Link ℓ → Crowd L D}
  (s : ∀ j, Stamp d ℓ 1 (C j))
  (law : ∀ j M, Ready j (redLabel e M) → ∀ w, High w →
    (s j).run 0 (rootPt here M w) = rootPt here (rim d ℓ M) (ℓ*w))

include law

private lemma enumerate (c : ℓ.Coprime D) (N : Label D) (hz : High z) :
    ∃ f : Ticket d ℓ N ≃ Lakes s (rootPt here N z),
      ∀ i M, (f ⟨i,M⟩).2.val = rootPt here M.val (initial i z) := by
  choose j hj hj' using fun M ↦ show ∃ j, Ready j (redLabel e M) ∧ _
    from ready_unique (redLabel e M)
  let f : Ticket d ℓ N → Lakes s (rootPt here N z) :=
    fun t ↦ ⟨j t.2.val,rootPt here t.2.val (initial t.1 z), by
      rw [law _ _ (hj _) _ (initial_pos _ hz),lifted.mp t.2.prop,initial_eq,
        rootPt_switch _ _ _ hz]⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,fun _ _ ↦ rfl⟩
  · rintro ⟨i,M⟩ ⟨k,N⟩ e
    have eq : j M.val = j N.val := congrArg Sigma.fst e
    exact unique c hz (hj _) (eq.symm ▸ hj _) (congrArg (fun t ↦ t.2.val) e)
  · rintro ⟨k,y,hy⟩
    obtain ⟨M,r,w,hw,ym⟩ : ∃ M, Ready k (redLabel e M) ∧ ∃ w, High w ∧ rootPt here M w = y := by
      obtain ⟨M,w,hw,rfl⟩ := onto_rootPt here y
      obtain ⟨γ,r⟩ := adapt_ready (redLabel e M) k
      rw [← redLabel_tag] at r
      exact ⟨_,r,_,mz_pos (det_pos γ) hw,rootPt_switch _ _ _ hw⟩
    obtain ⟨i,Q,r',eq⟩ := reach (N:=N) (d:=d) c hz hw r (by rw [← law k M r _ hw,ym,hy])
    have rq := hj' _ _ r'
    have eq' := eq.trans ym
    subst k
    cases eq'
    exact ⟨⟨i,Q⟩,rfl⟩

theorem rolls_link {E : EC ℚ} {φ : PoseD D E} {ψ : PoseD L E}
    (h : down d 0 ≫ φ.f = ψ.f) (c : ℓ.Coprime D) {a} (eig : Eigen φ ℓ a) :
    Rolls s φ ψ ((sheet d:ℤ)*a) := by
  refine ⟨sheet d * Fintype.card (Link ℓ), fun x ↦ ?_⟩
  obtain ⟨N,z,hz,rfl⟩ := onto_rootPt here x
  obtain ⟨f,hf⟩ := enumerate s law c N hz
  have step : Load (fun i : Link ℓ ↦ image φ (start i N) (initial i z))
      (Fintype.card (Link ℓ)) (a • image φ N z) := by
    refine ⟨Nat.card_eq_fintype_card,Fintype.card_pos,?_⟩
    rw [finsum_eq_sum_of_fintype,eig.spokes c N z hz]
  rw [mul_smul,natCast_zsmul]
  refine load_swap f ?_ (step.repeatOver (sheet_pos d)
    (fun i ↦ Gains d (start i N)) (fun i ↦ gains_card ..))
  rintro ⟨i,M⟩
  dsimp
  rw [hf,atRoot_eq h _ (initial_pos _ hz),M.prop]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever
