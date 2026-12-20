module

public import OAI.NumberTheory.BSD.C09.Vol.Full
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
public import OAI.NumberTheory.BSD.C10.Sec.Shorten
import OAI.NumberTheory.BSD.C09.Vol.Pair
import OAI.NumberTheory.BSD.Cat.Grid.Cyl

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C09.Player

open C10 ShaFiniteness Stage Obj HeckeWeil.AR Function

private theorem inf_sub_le {L : Type*} [ValLat L] {s t u v : L}
    (h : s ≤ t) (k : u ≤ v) :
    len (s ⊓ v) - len (s ⊓ u) ≤ gap t u - gap t v := by
  have hm := gap_mono_left (show s ⊓ v ≤ t ⊓ v from inf_le_inf h le_rfl) u
  simp only [gap_eq, inf_assoc, inf_eq_right.mpr k] at hm
  rw [gap_eq, gap_eq, sub_sub_sub_cancel_left]
  exact hm

private theorem tensor_step {C : Stage} [C.Tensor] [C.TensorVol]
    {X Y : C.Obj} {V : (X ⊗ₒ Y).Cut} {S : X.Cut}
    (h : V ≤ S ⊗ₛ ⊤) (U : Y.Cut) (M : X.Cut) :
    len (V ⊓ (M ⊗ₛ ⊤ ⊔ ⊤ ⊗ₛ U)) - len (V ⊓ (⊤ ⊗ₛ U)) ≤
      len (S ⊓ M) * (Y.vol - len U) := by
  refine (inf_sub_le h le_sup_right).trans_eq ?_
  rw [← Cut.cross, ← Cut.bot_cross, Cut.gap_tens_cross, Cut.gap_tens_cross, ← sub_mul]
  simp [gap_eq]

variable {G : PhaseGroup} {D : Deck G} (p : Player D) {α β γ : Type}

def shade [Finite γ] (a : Arena p.T γ) (j : γ) (r : Portion) : a.X.Cut :=
  a.cyl j (p.M.mask (a.w j) r)

def shadeJoin [Finite γ] (a : Arena p.T γ) (q : γ → Portion) : a.X.Cut :=
  ⨆ j, p.shade a j (q j)

variable [p.Full]
section
variable [Fintype γ] (w : γ → ℝ) (q : γ → Portion)

theorem shadeJoin_codim :
    (Arena.std p.T w).X.rank - len (p.shadeJoin (Arena.std p.T w) q) =
      ∏ j, min ((q j).len : ℝ) (max (w j) 0) := by
  have hc := Cut.codim_crossMany (fun j => p.M.mask (w j) (q j))
  rw [Cut.crossMany_eq_iSup_cyl] at hc
  refine hc.trans (Finset.prod_congr rfl fun j _ => ?_)
  change (p.T.tape (w j)).rank - _ = _
  rw [p.M.length, p.T.rank]
  rcases le_total (w j) 0 with h|h
  · have h' : w j - (q j).len ≤ 0 := sub_nonpos.mpr (h.trans (q j).len.coe_nonneg)
    rw [max_eq_right h, max_eq_right h', sub_self, min_eq_right (q j).len.coe_nonneg]
  · rw [max_eq_left h, sub_sup, sub_sub_cancel, sub_zero]

theorem shadeJoin_codim_le :
    (Arena.std p.T w).X.rank - len (p.shadeJoin (Arena.std p.T w) q) ≤
      ∏ j, ((q j).len : ℝ) := by
  rw [shadeJoin_codim]
  exact Finset.prod_le_prod₀
    (fun j _ => le_min (q j).len.coe_nonneg (le_max_right _ _))
    (fun _ _ => min_le_left ..)

theorem shadeJoin_codim_of_le (h : ∀ j, ((q j).len : ℝ) ≤ w j) :
    (Arena.std p.T w).X.rank - len (p.shadeJoin (Arena.std p.T w) q) =
      ∏ j, ((q j).len : ℝ) := by
  rw [shadeJoin_codim]
  exact Finset.prod_congr rfl fun j _ => min_eq_left ((h j).trans (le_max_left ..))

end

variable [ArenaAPI]

/-- Adding one mask after masking a disjoint set. -/
theorem shade_step [Fintype α] [Fintype β] [Finite γ] [DecidableEq α]
    (d : Arena p.T γ) (B : WGraph γ) {f : α ↪ γ} {g : β ↪ γ}
    (s : Partition f g) (j : α) (r : Portion) (q : β → Portion) :
    let V := d.sec (B.profile G)
    let U := ⨆ k, p.shade d (g k) (q k)
    len (V ⊓ (p.shade d (f j) r ⊔ U)) - len (V ⊓ U) ≤
      restrictVol p.N B d.w f j r.len * ∏ k, ((q k).len : ℝ) := by
  intro V U
  let a := Arena.std p.T (d.w ∘ f)
  let b := Arena.std p.T (d.w ∘ g)
  obtain ⟨e⟩ := (d.pull s.equiv).exists_iso (a.pair b)
    (funext (by rintro (_ | _) <;> rfl))
  let S := a.sec ((B.sub f).profile G)
  have hV : e.e.fiber.cut V ≤ S ⊗ₛ (⊤ : b.X.Cut) := by
    dsimp only [V]
    rw [← d.pull_sec s.equiv, e.map_sec]
    exact (a.pair_sec_le b _).trans (Cut.tens_mono le_rfl le_top)
  have hU : e.e.fiber.cut U = (⊤ : a.X.Cut) ⊗ₛ p.shadeJoin b q := by
    rw [shadeJoin, Cut.tens_iSup]
    dsimp only [U]
    rw [map_iSup]
    exact iSup_congr fun k => e.map_cyl (.inr k) (fun w => p.M.mask w (q k))
  have hM : e.e.fiber.cut (p.shade d (f j) r) = p.shade a j r ⊗ₛ (⊤ : b.X.Cut) :=
    e.map_cyl (.inl j) (fun w => p.M.mask w r)
  have hlen : len (S ⊓ p.shade a j r) = restrictVol p.N B d.w f j r.len :=
    p.len_sec_mask a (B.sub f) j r
  rw [← e.e.fiber.len_cut, ← e.e.fiber.len_cut (V ⊓ U),
      map_inf, map_inf, map_sup, hM, hU, ← hlen]
  exact (tensor_step hV _ _).trans
    (mul_le_mul_of_nonneg_left (p.shadeJoin_codim_le ..) (len_nonneg _))

omit [ArenaAPI] in
private theorem partition_compl (g : β ↪ γ) :
    Partition (Embedding.subtype (fun i => i ∉ Set.range g)) g where
  disjoint i j h := i.2 ⟨j,h.symm⟩
  cover k := by
    by_cases hk : k ∈ Set.range g
    · exact .inr hk
    · exact .inl ⟨⟨k,hk⟩,rfl⟩

/-- Zero loss from full masks. -/
theorem shade_full_any [Fintype β] (d : Cfg) (i : Ind)
    {B : WGraph (d.NodeAll (spanN i))}
    (hB : ∀ y x, B (d.viaAnc y) (d.viaNode x) = d.graph p.N.a i (d.viaAnc y) (d.viaNode x))
    (e : β ↪ d.Node (spanN i)) (q : β → Portion)
    (hq : ∀ j, d.fullWidth p.N.a (e j) ≤ ((q j).len : ℝ)) :
    let a := Arena.std p.T (d.widthAll p.N.a i)
    let V := a.sec (B.profile G)
    len (V ⊓ ⨆ j, p.shade a (d.viaNode (e j)) (q j)) = 0 := by
  classical
  intro a V
  let M j := p.shade a (d.viaNode (e j)) (q j)
  suffices h : ∀ s : Finset β, len (V ⊓ s.sup M) = 0 by
    rw [← Finset.sup_univ_eq_iSup]
    exact h _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, inf_bot_eq, len_bot]
  | @insert j s hj ih =>
    let k := e.trans d.viaNode
    let g : s ↪ d.NodeAll (spanN i) := (Embedding.subtype _).trans k
    let f := Embedding.subtype (fun z => z ∉ Set.range g)
    have hf (y) : d.viaAnc y ∈ Set.range f := by
      refine ⟨⟨_,?_⟩,rfl⟩
      rintro ⟨v,h⟩
      exact (d.viaPartition _).disjoint (e v) y h
    have hj' : k j ∉ Set.range g := by
      rintro ⟨v,h⟩
      exact hj (k.injective h ▸ v.property)
    rw [Finset.sup_insert]
    refine le_antisymm ?_ (len_nonneg _)
    suffices h : len (V ⊓ (M j ⊔ s.sup M)) - len (V ⊓ s.sup M) ≤ 0 by
      exact (sub_nonpos.mp h).trans_eq ih
    rw [show s.sup M = ⨆ v : s, M v from
      (Finset.sup_eq_iSup s M).trans (iSup_subtype (f := fun v : s => M v)).symm]
    refine (p.shade_step a B (partition_compl g)
      ⟨_,hj'⟩ (q j) (fun v => q v)).trans_eq ?_
    exact mul_eq_zero_of_left (d.restrictVol_full_any p.N i hB hf (j := ⟨_,hj'⟩) rfl (hq j)) _

theorem shade_full [Fintype β] (d : Cfg) (i : Ind)
    (e : β ↪ d.Node (spanN i)) (q : β → Portion)
    (hq : ∀ j, d.fullWidth p.N.a (e j) ≤ ((q j).len : ℝ)) :
    let a := Arena.std p.T (d.widthAll p.N.a i)
    let V := a.sec ((d.graph p.N.a i).profile G)
    len (V ⊓ ⨆ j, p.shade a (d.viaNode (e j)) (q j)) = 0 :=
  p.shade_full_any d i (fun _ _ => rfl) e q hq

omit [ArenaAPI] in
private theorem sum_increments {L : Type*} [CompleteLattice L]
    {n : ℕ} (M : Fin n → L) (f : L → ℝ) (h : f ⊥ = 0)
    {b : Fin n → ℝ}
    (hstep : ∀ k,
      let U := ⨆ l : Set.Ioi k, M l
      f (M k ⊔ U) - f U ≤ b k) :
    f (⨆ k, M k) ≤ ∑ k, b k := by
  let tail (i : Fin (n+1)) := ⨆ k : Fin n, ⨆ _ : i.val ≤ k.val, M k
  have ht₀ : tail 0 = ⨆ k, M k := by simp [tail]
  have ht₁ : tail (Fin.last n) = ⊥ :=
    le_bot_iff.mp <| iSup_le fun k => iSup_le fun hk => (k.isLt.not_ge hk).elim
  have hs (k : Fin n) : tail k.succ = ⨆ l : Set.Ioi k, M l :=
    (iSup_subtype (f := fun l : Set.Ioi k => M l)).symm
  have hc (k : Fin n) : tail k.castSucc = M k ⊔ tail k.succ := by
    apply le_antisymm
    · refine iSup_le fun l => iSup_le fun hl => ?_
      rcases (show k ≤ l from hl).eq_or_lt with rfl|hlt
      · exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le l hlt le_rfl)
    · exact sup_le (le_iSup₂_of_le k le_rfl le_rfl)
        (iSup_mono fun l => iSup_le fun hl => le_iSup_of_le (Nat.le_of_lt hl) le_rfl)
  have e : f (tail 0) = ∑ k : Fin n, (f (tail k.castSucc) - f (tail k.succ)) := by
    rw [Finset.sum_sub_distrib, eq_sub_iff_add_eq]
    rw [← Fin.sum_univ_succ (fun i => f (tail i)), Fin.sum_univ_castSucc, ht₁, h, add_zero]
  rw [← ht₀, e]
  exact Finset.sum_le_sum fun k _ => by rw [hc, hs]; exact hstep k

/-- Loss bound for an auxiliary exit with the prescribed lengths. -/
theorem shade_aux (d : Cfg) (i : Ind) (j : d.aux.ix) (r : ℝ)
    (q : Fin (spanN i) → Portion)
    (hq : ∀ k, ((q k).len : ℝ) = AuxClone.len p.N.a (d.auxDiag j) r k) :
    let a := Arena.std p.T (d.widthAll p.N.a i)
    let V := a.sec ((d.graph p.N.a i).profile G)
    len (V ⊓ ⨆ k, p.shade a (d.clone j k) (q k)) ≤ d.budget p.N j r i := by
  intro a V
  refine sum_increments _ (fun U => len (V ⊓ U)) (by rw [inf_bot_eq, len_bot]) fun k => ?_
  intro U
  refine (p.shade_step a (d.graph p.N.a i) (d.step_partition j k)
    (d.lastVert j k) (q k) (fun l => q l)).trans_eq ?_
  simp only [hq]
  rw [Finset.prod_subtype (p := fun l => l ∈ Set.Ioi k) (Finset.Ioi k)
    (fun _ => Finset.mem_Ioi)]
  rfl

/-! ### The hidden rank of an exit -/

variable {c d : Cfg} {P : Pack palette}
  (f : Face c d P) (x : Exit P) (i : Ind)

def hidden : ℝ :=
  let a := Arena.std p.T (d.widthAll p.N.a i)
  len (a.sec ((d.graph p.N.a i).profile G) ⊓
    ⨆ z, p.shade a (f.detached z) (x.portion p.N.a z))

theorem hidden_full : p.hidden f (.full p.N.a P) i = 0 :=
  p.shade_full d i f.rest.node _ (by intro z; simp)

omit [ArenaAPI] in
theorem hidden_ord (v : P.Vert) (hv : ∀ w, w = v) (ha : IsEmpty P.aux.ix) :
    p.hidden f x i =
      p.N.vol (d.graph p.N.a i)
        (d.eff p.N.a i - Pi.single (.inl (f.rest.vert v)) ((x.ord v).len : ℝ)) := by
  have hz (z : P.Node (spanN i)) : z = .inl v := by
    cases z with
    | inl w => rw [hv w]
    | inr j => exact isEmptyElim j.1
  let : Unique (P.Node (spanN i)) := ⟨⟨.inl v⟩, hz⟩
  dsimp only [hidden]
  rw [iSup_unique]
  exact p.len_sec_mask (Arena.std p.T (d.widthAll p.N.a i)) (d.graph p.N.a i)
    (.inl (f.rest.vert v)) (x.ord v)

theorem hidden_aux (j : P.aux.ix) (hj : ∀ k, k = j) (hv : IsEmpty P.Vert) :
    p.hidden f x i ≤ d.budget p.N (f.rest.aux.emb j) (x.aux j) i := by
  have hs : Surjective (fun k => (.inr (j,k) : P.Node (spanN i))) := by
    rintro (v | ⟨l,k⟩)
    · exact isEmptyElim v
    · exact ⟨k, by rw [hj l]⟩
  dsimp only [hidden]
  rw [← hs.iSup_comp]
  exact p.shade_aux d i (f.rest.aux.emb j) (x.aux j)
    (fun k => x.portion p.N.a (.inr (j,k))) (by intro k; simp)

end OAI.NumberTheory.BSD.C09.Player
