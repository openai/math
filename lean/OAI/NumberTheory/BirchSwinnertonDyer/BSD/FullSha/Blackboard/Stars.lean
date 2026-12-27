module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Circle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Far

/-!
# The dial and the stars

Construction of labels for a packet. The sites are organized as
`t+w i` (t torsion, i in a small fixed alias set); `star_dial`
provides one label for each such representation. It augments
the torsion group by one cyclic factor per alias. This allows us
to choose, at **each** archimedean place, a character whose value on
the label of a site approximates one torus coordinate of the site.
The corresponding bin digitizes this character on the whole group.
`star_cells` discretizes the torus at a fine mesh in order to analyze
a single comparison required for the packet. Near pairs only shift
the bin slightly (quantitative disagreement requirement). Far pairs
are separated by linear forms (for later use with far multipliers).
The character agrees exactly with the chosen torus coordinate on torsion.
On each alias generator we round the coordinate of `w i` to the grid of
step `1/D`. Thus the angle of the label approximates the coordinate of
`t+w i` to within `1/D`, uniformly in the torsion translate `t`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

set_option autoImplicit false

namespace Blackboard
open Common Geo P2 Obs

variable {k : Knob} {s : Stage k} {P Γ I : Type} [AddCommGroup P] [AddCommGroup Γ]

local notation "T" => UnitAddCircle

structure StarDial (s : Stage k) (τ : Γ) (I : Type) where
  dial : Dial s
  trans : Γ →+ dial.Y
  tick_eq : trans τ = dial.tick 1
  tag : Γ → I → dial.Y

/-- Star label accuracy for an individual bin. -/
structure StarDial.View {τ : Γ} (d : StarDial s τ I)
    (incl : Γ →+ P) (w : I → P) (χ : P →+ T) where
  bin : d.dial.Bin
  angle : d.dial.Y →+ T
  read_eq (x) : bin.read x = digit s.r (angle x)
  trans_eq (x) : angle (d.trans x) = χ (incl x)
  tag_le (x i) : dist (angle (d.tag x i)) (χ (incl x + w i)) ≤ 1 / s.D

private lemma view_nonempty {τ : Γ} (d : StarDial s τ I)
    (incl : Γ →+ P) (w : I → P) (χ : P →+ T) (hχ : addOrderOf (χ (incl τ)) = s.r)
    (angle : d.dial.Y →+ T)
    (ht : ∀ x, angle (d.trans x) = χ (incl x))
    (hg : ∀ x i, dist (angle (d.tag x i)) (χ (incl x + w i)) ≤ 1 / s.D) :
    Nonempty (d.View incl w χ) := by
  refine ⟨⟨⟨fun y => digit s.r (angle y), ?_, ?_⟩, angle, fun _ => rfl, ht,hg⟩⟩
  · intro y
    simp_rw [map_add]
    refine digit_bijective_of_order _ _ (angle.comp d.dial.tick) ?_
    rw [AddMonoidHom.comp_apply, ← d.tick_eq, ht, hχ]
  · intro x z
    refine ⟨digit s.r (angle x) + digit s.r (angle z),
      digit s.r (angle x) + digit s.r (angle z) + 1, fun y e => ?_⟩
    rw [map_add, ← e]
    exact digit_add ..

lemma star_dial [Finite I] {τ : Γ} (hτ : addOrderOf τ = s.r) (n : ℕ)
    (hc : Nat.card Γ = s.D ^ n) (hl : n + Nat.card I ≤ k.u ^ 4)
    (incl : Γ →+ P) (w : I → P) :
    ∃ d : StarDial s τ I, ∀ χ : P →+ T, addOrderOf (χ (incl τ)) = s.r →
      Nonempty (d.View incl w χ) := by
  classical
  let pow : {f : ℤ →+ Γ // f s.r = 0} := ⟨
    { toFun := fun i => i • τ
      map_zero' := zero_smul _ _
      map_add' := fun i j => add_smul i j _ }, by
      change (s.r:ℤ) • τ = 0
      rw [natCast_zsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, hτ]⟩
  have he : ZMod.lift s.r pow 1 = τ := by
    rw [← Int.cast_one, ZMod.lift_coe]
    exact one_smul ℤ _
  let Y := Γ × (I → ZMod s.D)
  let trans := AddMonoidHom.inl Γ (I → ZMod s.D)
  have hc' : Nat.card Y = s.D ^ (n + Nat.card I) := by
    rw [Nat.card_prod,Nat.card_fun,Nat.card_zmod,hc,pow_add]
  have : BitSpace Y :=
    ⟨_,by rw [hc', Stage.D, s.pow_two_eq, ← pow_mul]⟩
  have hs : Nat.card Y ≤ s.pow (k.u ^ 8) := by
    rw [hc', show k.u ^ 8 = k.u ^ 4 * k.u ^ 4 by rw [← pow_add],
      Stage.D,s.pow_eq,s.pow_eq,pow_mul]
    exact pow_le_pow_right₀ (Nat.one_le_pow _ _ s.base_pos) hl
  let d : StarDial s τ I :=
    { dial := { Y, tick := trans.comp (ZMod.lift s.r pow), short := hs }
      trans := trans
      tick_eq := congrArg trans he.symm
      tag := fun x i => (x,Pi.single i 1) }
  refine ⟨d,fun χ hχ => ?_⟩
  obtain ⟨angle,ht,hg⟩ := exists_alias s.D (χ.comp incl) (fun i => χ (w i))
  exact view_nonempty d incl w χ hχ angle ht (fun x i => by rw [map_add]; exact hg x i)

variable {ι : Type} [Fintype ι]

/-- Torus positions at an archimedean place, with bi-Lipschitz constants. -/
structure Sky (P : Type) [AddCommGroup P] (ι : Type) [Fintype ι] (n : ℕ) (L : ℝ) where
  proj : P → PS.Point ι ℂ
  pos : P →+ (Fin n → T)
  gap_le (x y) : gap (proj x) (proj y) ≤ L * dist (pos x) (pos y)
  dist_le (x y) : dist (pos x) (pos y) ≤ L * gap (proj x) (proj y)

variable {L : ℝ} {n : ℕ}

def Sky.χ (p : Sky P ι n L) (z : Fin n) : P →+ T :=
  (Pi.evalAddMonoidHom (fun _ => T) z).comp p.pos

lemma Sky.primitive (p : Sky P ι n L) (x : P) (h : addOrderOf (p.pos x) = s.r) :
    ∃ z, addOrderOf (p.χ z x) = s.r := by
  rw [s.r_eq] at h ⊢
  exact torus_primitive s.n_pos _ h

/-- Resolution and gap parameters. -/
structure Mesh (s : Stage k) (g : Grain) (n : ℕ) (L : ℝ) where
  m : ℕ
  [pos : NeZero m]
  C : ℕ
  large : L * (1000 * L) ≤ C
  one_le : 1 ≤ L
  small : (m:ℝ)^n ≤ s.P ^ (g.c k)
  degree : (2*(C:ℝ)+1)^n ≤ s.P ^ (g.x k)
  small_prob : (s.r:ℝ)^2 * (2/s.D + (C+2:ℝ)/m) ≤ s.P ^ (-100 * g.x k)

attribute [instance] Mesh.pos

variable {K : Level} {g : Grain}

private lemma norm_embed (v : IPlace K) (x : K) : ‖v.complexEmbedding x‖ = v.abs x :=
  (v.norm_complexEmbedding x).trans (v.abs_eq x).symm

private def coords (v : IPlace K) (x : PS.Point ι K) : ι → K :=
  (exists_unit_coords x v.complexEmbedding).choose

private def amount (v : IPlace K) (x : PS.Point ι K) (f : ι → K) : ℝ :=
  v.abs (f ⬝ᵥ coords v x)

private lemma sharp_of {v : IPlace K} {x : PS.Point ι K} {f h : ι → K}
    {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : 100 * amount v x f ≤ amount v x h)
    (h₂ : δ ≤ amount v x h) :
    Sharp v δ x f h := by
  have hx : x.Coords (coords v x) := (exists_unit_coords ..).choose_spec.1
  intro a ha
  obtain ⟨c,-,rfl⟩ := coords_prop ha hx
  rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,map_mul,map_mul,mul_left_comm]
  refine ⟨mul_le_mul_of_nonneg_left h₁ (v.abs.nonneg c), fun i => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,map_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (v.abs.nonneg c)
  refine (mul_le_of_le_one_right hδ ?_).trans h₂
  rw [← norm_embed]
  exact (norm_le_pi_norm (v.complexEmbedding ∘ coords v x) i).trans
    (exists_unit_coords ..).choose_spec.2.le

private def arcGap (v : IPlace K) (x y : PS.Point ι K) : ℝ :=
  gap (x.map v.complexEmbedding) (y.map v.complexEmbedding)

private lemma cutter {S : Type} [Finite S] (v : IPlace K)
    (x y : PS.Point ι K) (z : S → PS.Point ι K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : ι → K, (∀ i, v.abs (f i) ≤ 3) ∧ (∀ i, SafeForm f (z i)) ∧
      (∀ i, amount v (z i) f ≤ arcGap v x (z i) + δ) ∧
      (∀ i, arcGap v x y ≤ amount v (z i) f + 2 * arcGap v y (z i) + δ) := by
  have hc (i) : (z i).Coords (coords v (z i)) := (exists_unit_coords ..).choose_spec.1
  obtain ⟨f,hf,he,ha,hb⟩ := separating_form v.complexEmbedding x y
    (fun i => (z i).map v.complexEmbedding) (fun i => v.complexEmbedding ∘ coords v (z i))
    (fun i => (hc i).map _) (fun i => (exists_unit_coords ..).choose_spec.2) _ hδ
  simp_rw [← RingHom.map_dotProduct] at he ha hb
  simp_rw [norm_embed] at ha hb
  refine ⟨f,fun i => ?_,fun i a h => ?_,ha,hb⟩
  · rw [← norm_embed]
    exact (norm_le_pi_norm (v.complexEmbedding ∘ f) i).trans hf
  · obtain ⟨c,hc,rfl⟩ := coords_prop h (hc i)
    rw [dotProduct_smul,smul_eq_mul]
    exact mul_ne_zero hc (fun e => he i (by rw [e,map_zero]))

private lemma separators_of {S : Type} [Finite S] (v : IPlace K)
    (x y : S → PS.Point ι K) (source target : S → Prop) (a b : PS.Point ι K)
    {δ R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (hx : ∀ t, source t → arcGap v a (x t) ≤ 2 * R)
    (hy : ∀ t, target t → arcGap v b (y t) ≤ 2 * R)
    (h : 1000 * R ≤ arcGap v a b) :
    Separators v δ x y source target := by
  let z := Sum.elim x y
  obtain ⟨f,hf,he,ha,hb⟩ := cutter v a b z hδ
  obtain ⟨f',hf',he',ha',hb'⟩ := cutter v b a z hδ
  rw [show arcGap v b a = arcGap v a b from gap_comm ..] at hb'
  refine ⟨f',f,hf',hf,fun i => he' (.inl i),fun i => he' (.inr i),
    fun i => he (.inl i),fun i => he (.inr i),fun t ht => ?_,fun t ht => ?_⟩
  · have h₁ := ha (.inl t)
    have h₂ := hb' (.inl t)
    simp only [z,Sum.elim_inl] at h₁ h₂
    apply sharp_of hδ.le <;> linarith [hx t ht]
  · have h₁ := ha' (.inr t)
    have h₂ := hb (.inr t)
    simp only [z,Sum.elim_inr] at h₁ h₂
    apply sharp_of hδ.le <;> linarith [hy t ht]

variable {S Y : Type} [AddCommGroup Y] [Finite Y]
variable (m : Mesh s g n L)

private lemma quiet (b : BinGame s K Y) (v : IPlace K)
    (angle : Y →+ T) (he : ∀ y, b.bin v y = digit s.r (angle y))
    (e : Y) (h : ‖angle e‖ ≤ 2/s.D + (m.C+2:ℝ)/m.m)
    (l : ℕ) (hl : l < s.r) :
    b.Quiet g v (l • e) := by
  simp only [BinGame.Quiet, he]
  refine (count_digit_change ..).trans ?_
  rw [map_nsmul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans ?_ m.small_prob
  rw [pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact norm_nsmul_le.trans (mul_le_mul (by exact_mod_cast hl.le) h
    (norm_nonneg _) (by positivity))

omit [Finite Y] in
private lemma displacement
    (p : Sky P ι n L) (i : Fin n)
    (z z' x y : P) (angle : Y →+ T) (a b e : Y)
    (ha : dist (angle a) (p.χ i x) ≤ 1/s.D)
    (hb : dist (angle b) (p.χ i y) ≤ 1/s.D)
    (he : angle e = p.χ i (z' - z))
    (hn : Neighbor m.C (cell m.m (p.pos (x+z))) (cell m.m (p.pos (y+z')))) :
    ‖angle (a-b-e)‖ ≤ 2/s.D + (m.C+2:ℝ)/m.m := by
  have hh : dist (p.χ i (x+z)) (p.χ i (y+z')) ≤ (m.C+2:ℝ)/m.m :=
    (dist_pi_le_iff (by positivity)).mp hn.dist_le i
  rw [dist_eq_norm, ← map_sub, show x+z-(y+z') = x-y-(z'-z) by abel,
    map_sub,map_sub, ← he] at hh
  rw [map_sub,map_sub,add_comm]
  refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add hh ?_)
  rw [← dist_eq_norm, dist_sub_right, dist_comm]
  exact (dist_sub_sub_le ..).trans ((add_le_add ha hb).trans (le_of_eq (by ring)))

private lemma card_bound (U : Set (Fin n → ZMod m.m)) :
    (Nat.card U : ℝ) ≤ s.P ^ (g.c k) := by
  refine le_trans ?_ m.small
  have h := Nat.card_le_card_of_injective (Subtype.val : U → _) Subtype.val_injective
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod] at h
  exact_mod_cast h

private lemma neighbors_bound (U : Set (Fin n → ZMod m.m))
    (a : Fin n → ZMod m.m) (q : U → Prop) (h : ∀ i, q i → Neighbor m.C a i) :
    (Nat.card {i // q i} : ℝ) ≤ s.P ^ (g.x k) := by
  refine le_trans ?_ m.degree
  have h' := (Nat.card_le_card_of_injective
    (fun i : {i // q i} => (⟨i.val.val, h _ i.property⟩ : {j // Neighbor m.C a j}))
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (Subtype.val (p := Neighbor m.C a)) e)))).trans
      (card_neighbor _ _)
  rw [Fintype.card_fin] at h'
  exact_mod_cast h'

private lemma near_gap (p : Sky P ι n L) (x y : P)
    (h : cell m.m (p.pos x) = cell m.m (p.pos y)) :
    gap (p.proj x) (p.proj y) ≤ 2 * (L / m.m) :=
  (p.gap_le x y).trans ((mul_le_mul_of_nonneg_left (dist_le_of_cell_eq h)
    (zero_le_one.trans m.one_le)).trans (le_of_eq (by ring)))

private lemma far_gap (p : Sky P ι n L) (x y : P)
    (h : ¬Neighbor m.C (cell m.m (p.pos x)) (cell m.m (p.pos y))) :
    1000 * (L / m.m) ≤ gap (p.proj x) (p.proj y) := by
  by_contra! hn
  apply h
  apply neighbor_of_dist_le
  refine (p.dist_le x y).trans ((mul_le_mul_of_nonneg_left hn.le
    (zero_le_one.trans m.one_le)).trans ?_)
  rw [← mul_div_assoc,← mul_div_assoc]
  gcongr
  exact m.large

theorem star_cells [Finite S]
    (b : BinGame s K Y) (v : IPlace K) (p : Sky P ι n L)
    (angle : Y →+ T) (ha : ∀ y, b.bin v y = digit s.r (angle y))
    (i : Fin n) (label : S → Y) (site : S → P)
    (hl : ∀ t, dist (angle (label t)) (p.χ i (site t)) ≤ 1/s.D)
    (e : Y) (z z' : P) (he : angle e = p.χ i (z'-z))
    (x y : S → PS.Point ι K)
    (hx : ∀ t, (x t).map v.complexEmbedding = p.proj (site t + z))
    (hy : ∀ t, (y t).map v.complexEmbedding = p.proj (site t + z')) :
    ∃ c : Geo.Cells b g label v e, ∀ r t, ¬c.near r t →
      Separators v (1/m.m) x y (fun i => c.source i = r) (fun j => c.target j = t) := by
  let key (a : P) (t) := cell m.m (p.pos (site t + a))
  let c : Geo.Cells b g label v e :=
    { I := Set.range (key z)
      J := Set.range (key z')
      source := Set.rangeFactorization _
      target := Set.rangeFactorization _
      near := fun r t => Neighbor m.C r.val t.val
      smallI := card_bound m _
      smallJ := card_bound m _
      valenceI := fun r => neighbors_bound m _ r _ fun _ => id
      valenceJ := fun t => neighbors_bound m _ t _ fun _ => Neighbor.symm
      agrees := fun r t h => quiet m b v angle ha _
        (displacement m p i z z' _ _ angle _ _ _ (hl r) (hl t) he h) }
  refine ⟨c, ?_⟩
  rintro ⟨_,r,rfl⟩ ⟨_,t,rfl⟩ h
  have hm : 0 < m.m := NeZero.pos _
  apply separators_of v x y _ _ (x r) (y t) (by positivity)
    (div_le_div_of_nonneg_right m.one_le (by positivity))
  all_goals simp only [arcGap,hx,hy]
  · exact fun _ h' => near_gap m p _ _ (congrArg Subtype.val h'.symm)
  · exact fun _ h' => near_gap m p _ _ (congrArg Subtype.val h'.symm)
  · exact far_gap m p _ _ h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
