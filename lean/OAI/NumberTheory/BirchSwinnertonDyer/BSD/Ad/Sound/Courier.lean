module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Audit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Note.KernelScore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.LowRank

/-!
# Local postal costs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS Note
open scoped Classical

variable {e : Env} {A P Q : Slot} {n : ℕ}

lemma play_reindex (g : Op Q P) (f : Reindex A A) (v : Vec (P*A) n) (k : Q n) (r : A n) :
    play (g ⍟ f.mat ℂ) n v (k,r) = ∑ l, g n k l * v (l,(f n).symm r) := by
  rw [play_sum_entries]
  erw [Fintype.sum_prod_type]
  simp [kron_apply,Reindex.mat,Mat.graph, ← Equiv.eq_symm_apply]

lemma play_air (g : Op Q P) (v : Vec (P*A) n) (r : A n) (k : Q n) :
    play (air g) n v (k,r) = play g n (fun l => v (l,r)) k := by
  rw [air,play_sum_entries,play_sum_entries]
  erw [Fintype.sum_prod_type]
  simp [kron_apply,Matrix.one_apply]

variable {S : Type} [Fintype S]
def bus (f : S → Reindex A A) (a : S → Op P P) :
    Op (tag S * P * A) (P*A) :=
  ∑ i, air (plant i) ◆ (a i ⍟ (f i).mat ℂ)

def taxi (f : S → Reindex A A) (d : S → Op P P) :
    Op (P*A) (tag S * P * A) :=
  ∑ i, (d i ⍟ (f i).symm.mat ℂ) ◆ air (take i)


section
variable (f : S → Reindex A A) (a d : S → Op P P)

lemma play_bus (v : Vec (P*A) n) (i : S) (k : P n) (r : A n) :
    play (bus f a) n v ((i,k),r) = ∑ l, a i n k l * v (l,(f i n).symm r) := by
  simp [bus,Finset.sum_apply,play_air,play_reindex]

lemma play_taxi (v : Vec (tag S*P*A) n) (k : P n) (r : A n) :
    play (taxi f d) n v (k,r) = ∑ i, ∑ l, d i n k l * v ((i,l),f i n r) := by
  simp [taxi,Finset.sum_apply,play_reindex,play_air]

lemma taxi_bus (v : Vec (P*A) n) (k : P n) (r : A n) :
    play (taxi f d ◆ bus f a) n v (k,r) =
      ∑ l, (∑ i, ∑ m, d i n k m * a i n m l) * v (l,r) := by
  rw [play_mm,play_taxi]
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm (f:=fun l i => ∑ m, d i n k m * (a i n m l * v (l,r)))]
  apply Finset.sum_congr rfl
  intro i _
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => by rw [play_bus]; simp [Finset.mul_sum]


variable [Nonempty S] [Live P] [Span e P] [Live A]

lemma carry_bus (x : Cloud e A) (ha : ∀ i, e.Cost (a i) 0) :
    (batch P x).Carry (bus f a) (pack P fun i => perm (f i) x) := by
  let xx := fun i => perm (f i) x
  let X := pack P xx
  exact Finset.sum_induction _ (fun g => (batch P x).Carry g X)
    (fun _ _ h h' => Carry.add h h') (.zero cell_peers) fun i _ =>
    ((Carry.free .refl (ha i)).kron (Matches.perm (f i) x).fwd).mm ((packed (x:=xx)).has i).carry

lemma carry_taxi (x : Cloud e A) (hd : ∀ i, e.Cost (d i) 0) :
    (pack P fun i => perm (f i) x).Carry (taxi f d) (batch P x) := by
  let xx := fun i => perm (f i) x
  let X := pack P xx
  exact Finset.sum_induction _ (fun g => X.Carry g (batch P x))
    (fun _ _ h h' => Carry.add h h') (.zero cell_peers) fun i _ =>
      ((packed (x:=xx)).gives i).carry.mm ((Carry.free .refl (hd i)).kron (Matches.perm (f i) x).bwd)

end


private lemma lane_rank (g : Op (Q*A) P)
    (W : Submodule ℂ (Q n → ℂ))
    (h : ∀ v, ∀ r : A n, (fun k => play g n v (k,r)) ∈ W) :
    (g n).rank ≤ Module.finrank ℂ W * A.card n := by
  let lane : LinearMap.range (play g n) →ₗ[ℂ] A n → W :=
    { toFun := fun w r => ⟨fun k => w.1 (k,r), by obtain ⟨_,v,rfl⟩ := w; exact h v r⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective lane := by
    intro x y heq
    apply Subtype.ext; funext ⟨k,r⟩
    exact congrFun (congrArg Subtype.val (congrFun heq r)) k
  have := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype, Finset.sum_const,smul_eq_mul, mul_comm] at this
  exact this

section
variable [Live A] [Live P] [Live Q] [Span e P]

private lemma lane_carry {g : Op (Q*A) (P*A)} (hg : e.Admits g) (C : ℝ)
    (h : ∀ᶠ n in e.u, ∃ W : Submodule ℂ (Q n → ℂ), Module.finrank ℂ W ≤ C ∧
      ∀ v, ∀ r : A n, (fun k => play g n v (k,r)) ∈ W)
    (X : Cell e A P) (Y : Cell e A Q) :
    X.Carry g Y := by
  apply carry_low_rank hg
  have t := (e.tendsto.const_mul C).div (width_lim e P) Span.pos.ne'
  rw [mul_zero,zero_div] at t
  apply squeeze_zero' _ _ t

  · exact Eventually.of_forall (fun _ => by unfold Shape.dim; positivity)
  · filter_upwards [h] with n hn
    obtain ⟨W,hw,hy⟩ := hn
    rw [Pi.div_apply,mul_comm C,mul_div_mul_left _ _ (e.pos n).ne',
      ← mul_div_mul_right C (P.dim n) (A.dim_pos n).ne',
      Shape.dim_mul,Pi.mul_apply]
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (P.dim_pos n).le (A.dim_pos n).le)
    apply le_trans _ (mul_le_mul_of_nonneg_right hw (A.dim_pos n).le)
    unfold Shape.dim
    exact_mod_cast lane_rank g W hy
end


section
variable [Live A] {P' Q' : Slot} [Live P] [Span e P] [Live Q] [Span e Q] [Live P'] [Span e P'] [Live Q'] [Span e Q']

/-- Charge for multiple uses through the same adapter, given a separator and
negligible errors in every column. -/
private lemma column_charge
    {f : Op (Q*A) (P*A)} {T : Op (Q'*A) (P'*A)}
    {X : Cell e A P} {Y : Cell e A Q} {U : Cell e A P'} {V : Cell e A Q'}
    (hf : e.Admits f) (hT : e.Admits T)
    {a : S → Op (P*A) (P'*A)}
    {b : S → Op (Q*A) (Q'*A)}
    {d : S → Op (Q'*A) (Q*A)}
    (ha : ∀ u, U.Carry (a u) X)
    (hb : ∀ u, V.Carry (b u) Y)
    (hd : ∀ t, Y.Carry (d t) V)
    (sep : ∀ t u, ∀ᶠ n in e.u, (d t ◆ b u) n = (if t = u then 1 else 0))
    (C : ℝ)
    (err : ∀ u, ∀ᶠ n in e.u, ∃ W : Submodule ℂ (Q n → ℂ), Module.finrank ℂ W ≤ C ∧
      ∀ v, ∀ r : A n, (fun k => play (b u ◆ T - f ◆ a u) n v (k,r)) ∈ W) :
    Nat.card S * bill U T V ≤ bill X f Y := by
  have k (t u) : U.Carry ((d t ◆ f) ◆ a u - if t = u then T else 0) V := by
    have m : e.Admits (b u ◆ T - f ◆ a u) := by
      rw [sub_eq_add_neg]
      exact ((hb u).admits.mm hT).add (hf.mm (ha u).admits).neg
    have h := ((lane_carry m C (err u) U Y).mm (hd t)).neg
    rw [mm_sub, neg_sub, ← mm_assoc, ← mm_assoc] at h
    refine (carry_eventuallyEq cell_peers ?_).mp h
    filter_upwards [sep t u] with n hn
    rw [Mat.sub_apply,Mat.sub_apply,mm_apply _ T,hn]
    split <;> simp
  calc
    _ = ∑ _u : S, bill U T V := by simp [Nat.card_eq_fintype_card]
    _ = ∑ u, bill U ((d u ◆ f) ◆ a u) V := Finset.sum_congr rfl
      fun u _ => (bill_congr hT (by simpa using k u u)).symm
    _ ≤ _ := bill_independent (X' := fun _ => U) (Y' := fun _ => V) hf ha hd
      (fun u t h => by simpa [Ne.symm h] using k t u)

end


variable {L M : Run e}

/-- Stream of links. -/
abbrev Wire (S : Type) (L M : Run e) := ∀ n, Link S (L n) (M n)

def adapter (w : Wire S L M) : Test S L.slot M.slot :=
  fun n => Matrix.of fun p q => w n p.1 p.2 q.1 q.2

abbrev Kit (S : Type) (L : Run e) := ∀ n, Sorter S (L n)

def wheel (f : S → Reindex A A) (a : Kit S L) (u : S) :=
  bus f (fun i n => Matrix.of (a n i u) : S → Op L.slot L.slot)

def brake (f : S → Reindex A A) (d : Kit S L) (t : S) :=
  taxi f (fun i n => Matrix.of (d n t i) : S → Op L.slot L.slot)

lemma adapter_lane (w : Wire S L M) (v : Vec (tag S*L.slot*A) n) (r : A n) :
    (fun k => play (air (adapter w)) n v (k,r)) =
      delivered (w n) (fun k => v (k,r)) := by
  funext k
  rw [play_air,play_sum_entries]
  erw [Fintype.sum_prod_type]; rfl

lemma wheel_lane (f : S → Reindex A A) (a : Kit S L) (u : S)
    (v : Vec (L.slot*A) n) (r : A n) :
    (fun k => play (wheel f a u) n v (k,r)) =
      sorted (a n) u (fun i j => v (j,(f i n).symm r)) := by
  funext ⟨k,l⟩
  exact play_bus ..



private lemma decode (f : S → Reindex A A) (b d : Kit S L) (t u : S)
    (h : ∀ k l, (∑ i, ∑ m, d n t i k m * b n i u m l) =
      if t = u ∧ k = l then 1 else 0) :
    (brake f d t ◆ wheel f b u) n = if t = u then 1 else 0 := by
  let I : Op (L.slot*A) (L.slot*A) := if t = u then 1 else 0
  apply Eq.trans _ (show I n = _ by unfold I; split <;> rfl)
  apply play_ext
  intro v
  funext ⟨k,r⟩
  rw [brake,wheel,taxi_bus]
  calc
    _ = ∑ l : Fin (L n), (if t = u ∧ (k : Fin _) = l then 1 else 0) * v (l,r) :=
      Finset.sum_congr rfl (fun l _ => congrArg (· * _) (h k l))
    _ = _ := by unfold I; split <;> simp [*]


variable {X : Type} [MetricSpace X] [Surface X]
variable {H : Config X (S ⊕ S)} {D : X → ℕ} {δ : ℕ → S ⊕ S → ℂ}
variable [Nonempty S] [Live A]

/-- Delivering the letters through a postal adapter charges at least
one copy of the local transport bill for each label. -/
lemma courier
    {T : Op (M.slot*A) (L.slot*A)} {f : S ⊕ S → Reindex A A}
    (hT : e.Admits T)
    (hr : ∀ᶠ n in e.u, Remits (L:=L n) (M:=M n) H D (δ n) (fun i => f i n) (T n))
    {w : Wire S L M} {C : ℝ}
    (hw : e.Tame (adapter w))
    (hp : ∀ᶠ n in e.u, Postal H D (δ n) (w n) C)
    (x y : Cloud e A) :
    Nat.card S * bill (batch L.slot x) T (batch M.slot y) ≤
      audit (adapter w) (fun i => perm (f (.inl i)) x) (fun i => perm (f (.inr i)) y) := by
  unfold Postal at hp
  obtain ⟨a,h⟩ := eventually_select hp
  obtain ⟨b,h⟩ := eventually_select h
  have hs := h.mono (fun _ hn => hn.2.2.1)
  unfold Separates at hs
  obtain ⟨d,hd⟩ := eventually_select hs
  let l := f ∘ Sum.inl
  let r := f ∘ Sum.inr
  refine column_charge (admits hw) hT (a:=wheel l a) (b:=wheel r b) (d:=brake r d)
    ?_ ?_ ?_ ?_ C ?_
  · intro u
    apply carry_bus
    exact fun i => cost_entries (.const C) (h.mono (fun _ hn => hn.1 i u))
  · intro u
    apply carry_bus
    exact fun i => cost_entries (.const C) (h.mono (fun _ hn => hn.2.1 i u))
  · intro t
    apply carry_taxi
    exact fun i => cost_entries (.const C) (hd.mono (fun _ hn => hn.1 t i))
  · intro t u
    exact hd.mono fun _ hn => decode r b d t u fun k => hn.2 t k u
  · intro u
    filter_upwards [h,hr] with n hn hr
    obtain ⟨W,hC,hW⟩ := hn.2.2.2
    refine ⟨W,hC,fun v i => ?_⟩
    rw [play_sub,play_mm,play_mm]
    change ((fun k => play (wheel r b u) n (play T n v) (k,i)) -
      (fun k => play (air (adapter w)) n (play (wheel l a u) n v) (k,i))) ∈ W
    rw [wheel_lane, adapter_lane]
    erw [wheel_lane (L:=L) l a u v i]
    exact hW _ _ (hr v i) u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
