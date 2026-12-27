module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.DualPipe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Fertile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Limit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Opposed.Opposed

/-!
# Badge induction

Assembly of packets from staggered columns and toric examples.
For the latter, identify the limiting toric index by induction
and the arithmetic Tate detection rule (taken as hypothesis).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Ad.Door Common.TruncPath Plate Filter Topology Matrix
open VHS hiding high
open scoped TensorProduct

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Flag levels within [-m,m] (other bound by self-duality). -/
@[expose] def BandFits (S : Seed L t a ι) (m : ℕ) : Prop :=
  ∀ u, S.F u ((m:ℤ)+1) = ⊥

/-- The input toric example: a row to Q(-m), nonzero on level m
of actual flags near cusp. -/
structure ToricExample (S : Seed L t a ι) (m : ℕ) : Prop where
  band : BandFits S m
  polar : LeafForm S.leaf S.B
  row : ∃ r, S.leaf.Hom (Leaf.tate (-(m:ℤ))) r ∧
    ∀ᶠ τ in high, ∃ x ∈ S.near τ m, r.baseChange ℂ x ≠ 0

variable {S : Seed L t a ι} {m : ℕ}

private theorem lim_dual (S : Seed L t a ι) :
    SelfDual S.BC S.limit :=
  S.cusp.selfDual_limit <| .of_forall fun _ ↦ S.opposed _

private theorem BandFits.limit (h : BandFits S m) : S.limit ((m:ℤ)+1) = ⊥ := by
  have := high_neBot
  obtain ⟨_,E,_,_,he⟩ := S.cusp.transport
  obtain ⟨τ,hτ,_,hf⟩ := he.exists
  let A := twist (S.MC t.turn) τ * E τ
  have hu : IsUnit A := (S.cusp.quasi.twist_unit τ).mul hτ
  change S.F (t.mark τ) = pushFil A S.limit at hf
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  have hz := mulVec_mem_pushFil A hx
  rw [←hf, h] at hz
  change A *ᵥ x = 0 at hz
  change x = 0
  rw [←mat_inv_mulVec hu x, hz, mulVec_zero]

theorem BandFits.bot (h : BandFits S m) : S.far ((m:ℤ)+1) = ⊥ := by
  ext
  simp [S.mem_far, h.limit]

theorem BandFits.top (h : BandFits S m) : S.far (-(m:ℤ)) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  rw [S.mem_far, lim_dual, show 1 - -(m:ℤ) = m+1 by omega, h.limit]
  simp

private theorem lim_index (S : Seed L t a ι) {v : ι → ℚ} (hv : v ≠ 0) (hm : S.leaf.mono v = v)
    {j : ℤ} (hj : BC.col ℚ ℂ ι (1 ⊗ₜ v) ∈ S.limit (-j)) :
    0 ≤ j := by
  by_contra! hneg
  let f := algebraMap ℚ ℂ
  rw [←S.mem_far] at hj
  have hx := S.far_antitone (show 1 ≤ -j by omega) hj
  rw [S.mem_far, show BC.col ℚ ℂ ι (1 ⊗ₜ v) = f ∘ v by ext; rw [BC.col_tmul, one_mul]; rfl] at hx
  have e : f ∘ v = 0 := S.cusp.eq_zero_limit (.of_forall fun _ ↦ S.opposed _) (by
    ext; simp [f]) (by
    have h := funext (f.map_mulVec (extendMat ℚ (S.M t.turn)) v)
    rw [S.leaf_mono] at hm
    have he : f.mapMatrix (extendMat ℚ (S.M t.turn)) = S.MC t.turn := by
      ext; simp [f, System.MC, extendMat]
    rw [hm] at h
    rw [←he]; exact h.symm) hx
  exact hv <| funext fun i ↦ (map_eq_zero f).mp (congrFun e i)

private def Stamp (S : Seed L t a ι) (b : ℤ) : Prop :=
  ∃ p : Pipe S.leaf (Leaf.tate b), p.Edge S.far (-b) ∧ ∀ᶠ τ in high, p.Edge (S.near τ) (-b)

private theorem balance {κ : Type} [Fintype κ] [DecidableEq κ] {R : Seed L t a κ}
    (rule : ToricRule) (gen : (S.tensor R).Generates)
    {b j : ℤ} {p : Pipe S.leaf (Leaf.tate b)}
    (hp : p.Edge S.far j) (hR : Stamp R j) :
    b + j = 0 := by
  obtain ⟨q,hq,_⟩ := hR
  apply rule _ gen ((q.tag S).thenPipe ((p.twist j).cast rfl (Leaf.twist_tate b j)))
  simpa only [Pipe.Edge, Pipe.hits_thenPipe, Pipe.hits_cast, Pipe.hits_twist,
    Pipe.hits_tag_far _ _ hq, sub_neg_eq_add, zero_add, add_zero, add_comm _ j] using hp

private theorem stamps (rule : ToricRule) (h : ToricExample S m) (gen : S.Generates)
    (partners : ∀ j : ℕ, 0 < j → j < m →
      ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (R : Seed L t a κ),
        Stamp R j ∧ (S.tensor R).Generates) :
    Stamp S (-(m:ℤ)) ∧ Stamp S m := by
  have : high.NeBot := high_neBot
  obtain ⟨r,hr,he⟩ := h.row
  have hne : r ≠ 0 := by
    rintro rfl
    obtain ⟨_,_,_,hne⟩ := he.exists
    simp at hne
  have hnear : ∀ᶠ τ in high, hr.pipe.Edge (S.near τ) m := by
    filter_upwards [he]
    rintro τ ⟨x,hx,hne'⟩
    constructor
    · rw [hr.hits_pipe]
      exact (Pipe.line_top_or_bot _).resolve_right fun e ↦ hne' (e.le ⟨x,hx,rfl⟩)
    · rw [show S.near τ ((m:ℤ)+1) = ⊥ by ext; simp [S.mem_near, h.band _], Pipe.hits_bot]
  have hf : hr.pipe.Full := by obtain ⟨_,e⟩ := hnear.exists; exact e.full
  obtain ⟨j,⟨_,hle⟩,hj⟩ := hr.pipe.exists_edge (F := S.far)
    (show -(m:ℤ) ≤ m by omega)
    (by rw [h.band.top]; exact hr.pipe.full_iff.mp hf)
    (by rw [h.band.bot, Pipe.hits_bot])
  obtain ⟨v,p,hv,hm,hd⟩ := h.polar.dual hr hne
  obtain ⟨hvf,hpf⟩ := hd S.mem_far (lim_dual S) hj
  have hj0 := lim_index S hv hm hvf
  have heq : j = m := by
    rcases hj0.eq_or_lt with hj0|hj0
    · have := rule _ gen hr.pipe (hj0.symm ▸ hj)
      omega
    by_contra hjm
    obtain ⟨κ,_,_,R,hR,hgen⟩ := partners j.toNat (by omega) (by omega)
    rw [show (j.toNat:ℤ) = j by omega] at hR
    have := balance rule hgen hj hR
    omega
  subst j
  constructor
  · refine ⟨hr.pipe, ?_⟩
    rw [neg_neg]
    exact ⟨hj,hnear⟩
  · rw [←neg_neg (m:ℤ)]
    refine ⟨p, ?_⟩
    rw [neg_neg (-(m:ℤ))]
    refine ⟨hpf, ?_⟩
    filter_upwards [hnear] with τ hτ
    exact (hd (S.mem_near τ) (S.opposed _).selfDual hτ).2

/-- Discrete shifts to request when making a packet. -/
abbrev Shift (n : ℕ) := Set.Icc 1 n

/-- Twist a column (or pair) using later staggered badges. -/
theorem prompt_of_stagger {n : ℕ} {r N : Shift n → ℕ} {u : ℂ → Univ t.base}
    (rule : ToricRule) (stag : ∀ i j, i ≠ j → N i ≤ r j ∨ N j ≤ r i)
    (toric : ∀ i : Shift n, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (T : Seed L t a κ), Fertile T u (r i) (N i) ∧ ToricExample T i)
    (hm : m ≤ n) {j R : ℕ} (hg : Fertile S u j R) (hR : ∀ i, R ≤ r i) :
    Prompt S m := by
  have both (i : Shift n) : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (S : Seed L t a κ), Fertile S u (r i) (N i) ∧
        Stamp S (-(i.val:ℤ)) ∧ Stamp S i.val := by
    induction i using (measure fun x : Shift n ↦ x.val).wf.induction with
    | h i ih =>
      obtain ⟨κ,_,_,S,hf,hS⟩ := toric i
      refine ⟨κ,_,_,S,hf,stamps rule hS hf.generates ?_⟩
      intro j hj0 hji
      let k : Shift n := ⟨j,hj0,hji.le.trans i.property.2⟩
      obtain ⟨κ',_,_,R,hf',_,hr⟩ := ih k hji
      have hki : i ≠ k := fun e ↦ hji.ne (congrArg Subtype.val e.symm)
      exact ⟨κ',_,_,R,hr,(hf.pair hf' (stag _ _ hki)).generates⟩
  refine ⟨hg.generates,?_⟩
  intro b hb hb'
  rw [abs_le] at hb'
  let i : Shift n := ⟨b.natAbs,by omega,by omega⟩
  obtain ⟨κ,_,_,S,hf,hl,hr⟩ := both i
  have hs : Stamp S b := by
    rcases show b = -(i.val:ℤ) ∨ b = (i.val:ℤ) by dsimp [i]; omega with h|h
    · exact h.symm ▸ hl
    · exact h.symm ▸ hr
  obtain ⟨p,hp,hpe⟩ := hs
  exact ⟨κ,_,_,S,p,hp,hpe,(hg.pair hf (.inl (hR i))).generates⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
