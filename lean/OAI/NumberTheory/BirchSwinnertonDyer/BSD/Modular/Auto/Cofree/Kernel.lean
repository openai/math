module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Cofree.Cross

/-!
# The crossing kernel

We sum signed crossings over rational translates. A path in one
window produces a partial symbol on the other.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open OnePoint
open scoped MatrixGroups

namespace BSD.Modular.Auto.Cofree

open scoped Classical

@[no_expose] def bare (Q R : Arc) (r : GQ) : ℤ :=
  if Q.In .A ∧ R.In .B then cross Q.a Q.b (r • R.a) (r • R.b) else 0

@[no_expose] def summand (K : Level) (Q R : Arc) (r : GQ) : ℤ :=
  if Moves K R.g r Q.g then bare Q R r else 0

@[no_expose] def X (K : Level) (Q R : Arc) : ℤ :=
  ∑ᶠ r, summand K Q R r

namespace X

variable {K J : Level} {Q R : Arc}

lemma support (hk : K ≤ neat) (Q R : Arc) :
    (summand K Q R).support.Finite := by
  refine (finite_crossing_moves K Q.g R.g Q.a Q.b R.a R.b).subset ?_
  intro r h
  simp [summand,bare] at h
  exact ⟨h.1,h.1.disj hk h.2.1 h.2.2.1,h.2.2.2⟩


lemma out_left (h : ¬ Q.In .A) : X K Q R = 0 := by
  simp [X,summand,bare,h]

lemma out_right (h : ¬ R.In .B) : X K Q R = 0 := by
  simp [X,summand,bare,h]

lemma add_left (hk : K ≤ neat) {g a b c}
    (ha : inside .A g a) (hb : inside .A g b) (hc : inside .A g c) (R) :
    X K ⟨g,a,b⟩ R + X K ⟨g,b,c⟩ R = X K ⟨g,a,c⟩ R := by
  unfold X
  rw [← finsum_add_distrib (support hk _ _) (support hk _ _)]
  refine finsum_congr fun r => ?_
  simp only [summand,bare,Arc.In,ha,hb,hc]
  split_ifs <;> simp [cross_add_left]

lemma add_right (hk : K ≤ neat) (Q) {g a b c}
    (ha : inside .B g a) (hb : inside .B g b) (hc : inside .B g c) :
    X K Q ⟨g,a,b⟩ + X K Q ⟨g,b,c⟩ = X K Q ⟨g,a,c⟩ := by
  unfold X
  rw [← finsum_add_distrib (support hk _ _) (support hk _ _)]
  refine finsum_congr fun r => ?_
  simp only [summand,bare,Arc.In,ha,hb,hc]
  split_ifs <;> simp [cross_add_right]


lemma rat_left (Q R : Arc) (s) : X K (Q.rat s) R = X K Q R := by
  unfold X
  rw [← finsum_comp_equiv (Equiv.mulLeft s)]
  refine finsum_congr fun r => ?_
  simp only [Equiv.coe_mulLeft,summand,bare,Arc.in_rat]
  simp [Moves,Arc.rat,mul_smul,mul_assoc,cross_rat]

lemma rat_right (Q R : Arc) (s) : X K Q (R.rat s) = X K Q R := by
  unfold X
  rw [← finsum_comp_equiv (Equiv.mulRight s⁻¹)]
  refine finsum_congr fun r => ?_
  simp only [Equiv.coe_mulRight,summand,bare,Arc.in_rat]
  simp [Moves,Arc.rat,mul_smul,mul_assoc]

private lemma bare_left (Q R : Arc) {k} (hk : k ∈ safe) (r) :
    bare (Q.shift k) R r = bare Q R r := by
  simp only [bare,Q.in_shift hk]; rfl

private lemma bare_right (Q R : Arc) {k} (hk : k ∈ safe) (r) :
    bare Q (R.shift k) r = bare Q R r := by
  simp only [bare,R.in_shift hk]; rfl


private lemma move_left (Q R : Arc) (k r) :
    Moves K R.g r (Q.shift k).g ↔ k⁻¹ * (Q.g⁻¹ * ratG r * R.g) ∈ K.sub := by
  simp [Arc.shift,Moves,mul_assoc]

private lemma move_right (Q R : Arc) (k r) :
    Moves K (R.shift k).g r Q.g ↔ (Q.g⁻¹ * ratG r * R.g) * k ∈ K.sub := by
  simp [Arc.shift,Moves,mul_assoc]

lemma left (hk : K ≤ neat) {k} (h : k ∈ K.sub) (Q R : Arc) :
    X K (Q.shift k) R = X K Q R := by
  refine finsum_congr fun r => ?_
  simp only [summand,move_left,bare_left _ _ (level_safe hk h),
    K.sub.mul_mem_cancel_left (inv_mem h)]
  rfl

lemma right (hk : K ≤ neat) {k} (h : k ∈ K.sub) (Q R : Arc) :
    X K Q (R.shift k) = X K Q R := by
  refine finsum_congr fun r => ?_
  simp only [summand,move_right,bare_right _ _ (level_safe hk h),
    K.sub.mul_mem_cancel_right h]
  rfl

lemma diagonal {n} (hn : n ∈ Subgroup.normalizer K.sub) (hs : n ∈ safe)
    (Q R : Arc) :
    X K (Q.shift n) (R.shift n) = X K Q R := by
  refine finsum_congr fun r => ?_
  have he : Moves K (R.shift n).g r (Q.shift n).g ↔ Moves K R.g r Q.g := by
    simpa [Moves,Arc.shift,mul_assoc] using
      (Subgroup.mem_normalizer_iff''.mp hn (Q.g⁻¹ * ratG r * R.g)).symm
  simp only [summand,he,bare_left _ _ hs,bare_right _ _ hs]

variable {ι : Type*} [Fintype ι] {d : ι → G}

private lemma sum_step (hj : J ≤ K) (hd : Reps J.sub K.sub d) (g : G) (z : ℤ) :
    (∑ i, if (d i)⁻¹*g ∈ J.sub then z else 0) =
      if g ∈ K.sub then z else 0 := by
  split
  next hg =>
    obtain ⟨i,hi⟩ := hd.cover _ hg
    rw [Fintype.sum_eq_single i,_root_.ite_eq_left hi]
    exact fun j h => _root_.ite_eq_right (fun hj => h (hd.uniq hj hi))
  next hg =>
    refine Finset.sum_eq_zero fun i _ => _root_.ite_eq_right fun hi => hg ?_
    simpa using K.sub.mul_mem (hd.mem i) (Level.sub_mono hj hi)

lemma trace_left (hk : K ≤ neat) (hj : J ≤ K) (hd : Reps J.sub K.sub d)
    (Q R : Arc) :
    ∑ i, X J (Q.shift (d i)) R = X K Q R := by
  rw [show (∑ i, X J (Q.shift (d i)) R) =
        ∑ᶠ r, ∑ i, summand J (Q.shift (d i)) R r from
      (finsum_sum_comm _ _ (fun _ _ => support (hj.trans hk) _ _)).symm]
  refine finsum_congr fun r => ?_
  have hs (i) := level_safe hk (hd.mem i)
  simp only [summand,move_left,bare_left _ _ (hs _)]
  exact sum_step hj hd _ _

private lemma sum_step' (hj : J ≤ K) (hd : Reps J.sub K.sub d) (g : G) (z : ℤ) :
    (∑ i, if g*d i ∈ J.sub then z else 0) =
      if g ∈ K.sub then z else 0 := by
  simpa only [← mul_inv_rev,Subgroup.inv_mem_iff] using sum_step hj hd g⁻¹ z

lemma trace_right (hk : K ≤ neat) (hj : J ≤ K) (hd : Reps J.sub K.sub d)
    (Q R : Arc) :
    ∑ i, X J Q (R.shift (d i)) = X K Q R := by
  rw [show (∑ i, X J Q (R.shift (d i))) =
        ∑ᶠ r, ∑ i, summand J Q (R.shift (d i)) r from
      (finsum_sum_comm _ _ (fun _ _ => support (hj.trans hk) _ _)).symm]
  refine finsum_congr fun r => ?_
  have hs (i) := level_safe hk (hd.mem i)
  simp only [summand,move_right,bare_right _ _ (hs _)]
  exact sum_step' hj hd _ _

/-! ## Probe count -/

private lemma moves_minus (hc : K.Centered) (g h : G) :
    Moves K h minus g ↔ g⁻¹*h ∈ K.sub := by
  rw [Moves, Subgroup.mem_center_iff.mp minus_center, mul_assoc]
  exact K.sub.mul_mem_cancel_left (minus_mem hc)


lemma count (hk : Nice K) {g h} (hg : g ∈ large) (hh : h ∈ large)
    (hl : Label h) :
    X K (probe g) (edge h) = if g⁻¹*h ∈ K.sub then 2 else 0 := by
  by_cases hlg : Label g
  swap
  · have hd : g⁻¹*h ∉ K.sub :=
      fun he => hlg ((label_coset (level_safe hk.le he)).mpr hl)
    rw [_root_.ite_eq_right hd]
    simp [X,summand,bare,probe,ends_deg hlg]
  have hin := hlg.probe_in hg
  have hbare (r) :
      bare (probe g) (edge h) r = cross (probe g).a (probe g).b (r • ∞) (r • pt 0) :=
    _root_.ite_eq_left ⟨hin,hl.edge_in⟩
  have hsupport :
      (summand K (probe g) (edge h)).support ⊆ ↑({1,minus} : Finset GQ) := by
    intro r hr
    simp [summand,hbare] at hr
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact probe_separates hg hlg (hr.1.integral hh hg)
      ((hr.1.hue hk.le _).trans hl.2) ⟨hr.1.disj hk.le hin hl.edge_in,hr.2⟩
  have h1 : Moves K (edge h).g 1 (probe g).g ↔ g⁻¹*h ∈ K.sub := by
    simp [Moves,edge,probe]
  rw [X,finsum_eq_sum_of_support_subset _ hsupport,
      Finset.sum_insert (by simpa using minus_ne.symm),Finset.sum_singleton]
  have hm : Moves K (edge h).g minus (probe g).g ↔ g⁻¹*h ∈ K.sub :=
    moves_minus hk.center g h
  simp only [summand,hbare,h1,hm,one_smul,minus_smul,hlg.cross_probe hg]
  split <;> norm_num

end X

/-! ## Localization in second variable -/

variable {p : Nat.Primes} {K J : Level}

/-- Crossings acting on a coefficient. -/
def Y (K : Level) : PMod p →+ V (V (PMod p)) where
  toFun z := V.mk fun Q => V.mk fun R => X K Q R • z
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [smul_add]

lemma Y_apply (K : Level) (z : PMod p) (Q R) : Y K z Q R = X K Q R • z := rfl

lemma Y_partial (hk : Nice K) (z : PMod p) : Partial .A (Y K z) where
  out h := V.ext fun _ => by simp [Y_apply,X.out_left h]
  rat Q r := V.ext fun _ => by simp [Y_apply,X.rat_left]
  cocycle ha hb hc := V.ext fun _ => by
    rw [V.add_apply,Y_apply,Y_apply,Y_apply,← add_smul,X.add_left hk.le ha hb hc]

lemma Y_partial_right (hk : Nice K) (z : PMod p) (Q : Arc) : Partial .B (Y K z Q) where
  out h := by simp [Y_apply,X.out_right h]
  rat R r := by simp [Y_apply,X.rat_right]
  cocycle ha hb hc := by
    rw [Y_apply,Y_apply,Y_apply,← add_smul,X.add_right hk.le Q ha hb hc]

lemma Y_fixed_right (hk : Nice K) (z : PMod p) (Q : Arc) : Fixed K (Y K z Q) :=
  fun _ h => V.ext fun _ => by simp [Y_apply,X.right hk.le h]

private lemma C_exists (t : Packet p) (hk : Nice K) :
    ∃ f : PMod p →+ V (H t), ∀ z Q, Link .B (Y K z Q) (f z Q) := by
  have h (z : PMod p) (Q) : ∃ x : H t, Link .B (Y K z Q) x := by
    obtain ⟨m,hz⟩ := z.exists_killed
    refine (Y_partial_right hk z Q).link t hk (Y_fixed_right hk z Q)
      (pow_ne_zero m p.property.ne_zero) ?_
    rw [← V.nsmul_apply, ← map_nsmul, hz, map_zero, V.zero_apply]
  choose f hf using h
  refine ⟨⟨⟨fun z => V.mk (f z), ?_⟩,?_⟩,hf⟩
  · exact V.ext fun Q => (hf 0 Q).congr Link.zero (by simp)
  · exact fun x y => V.ext fun Q =>
      (hf _ Q).congr ((hf x Q).add (hf y Q)) (by simp)

/-- Kernel localized in second variable. -/
@[no_expose] def C (t : Packet p) (hk : Nice K) : PMod p →+ V (H t) :=
  (C_exists t hk).choose

namespace C

variable (t : Packet p) (hk : Nice K) (z : PMod p)

lemma link (Q) : Link .B (Y K z Q) (C t hk z Q) :=
  (C_exists t hk).choose_spec _ _

lemma is_partial : Partial .A (C t hk z) :=
  (Y_partial hk z).rel Link.zero Link.add Link.unique (link t hk z)

lemma fixed_right (Q) : Fixed K (C t hk z Q) :=
  (link t hk z Q).fixed hk.le (Y_fixed_right hk z Q)

lemma killed {m : ℕ} (hz : m • z = 0) : m • C t hk z = 0 := by
  rw [← map_nsmul,hz,map_zero]

lemma killed_right {m : ℕ} (hz : m • z = 0) (Q) : m • C t hk z Q = 0 :=
  V.ext_iff.mp (killed t hk z hz) Q

lemma fixed_left : Fixed K (C t hk z) :=
  (V.fixed_iff ..).mpr fun k h Q =>
    (link t hk z (Q.shift k)).congr (link t hk z Q)
      (V.ext fun _ => by simp [Y_apply,X.left hk.le h])

lemma shift {n} (hn : n ∈ Subgroup.normalizer K.sub) (hs : n ∈ safe) (Q : Arc) :
    C t hk z (Q.shift n) = n⁻¹ • C t hk z Q := by
  rw [← smul_eq_iff_eq_inv_smul]
  refine ((link t hk z _).translate hs).congr (link t hk z Q) (V.ext fun R => ?_)
  simp [Y_apply,X.diagonal hn hs]

variable {ι : Type*} [Fintype ι] {d : ι → G}

lemma trace_left (hj : Nice J) (h : J ≤ K) (hd : Reps J.sub K.sub d)
    (Q : Arc) :
    ∑ i, C t hj z (Q.shift (d i)) = C t hk z Q := by
  refine (Link.sum _ (fun i => link t hj z (Q.shift (d i)))).congr
    (link t hk z Q) (V.ext fun R => ?_)
  simp only [V.sum_apply,Y_apply,← Finset.sum_smul,X.trace_left hk.le h hd]

lemma trace_right (hj : Nice J) (h : J ≤ K) (hd : Reps J.sub K.sub d)
    (Q : Arc) :
    ∑ i, d i • C t hj z Q = C t hk z Q := by
  have hs i := level_safe hk.le (hd.mem i)
  refine (Link.sum _ (fun i => (link t hj z Q).translate (hs i))).congr
    (link t hk z Q) (V.ext fun R => ?_)
  simp only [V.sum_apply,V.smul_apply,Y_apply,← Finset.sum_smul,X.trace_right hk.le h hd]

end C


/-! ## Reconstruction -/

private lemma half_exists (t : Packet p) : ∃ a : ℤ_[p], a * 2 = 1 :=
  IsUnit.exists_left_inv (by
    rw [show (2 : ℤ_[p]) = (↑(2 : ℕ)) by simp, PadicInt.isUnit_iff,
      PadicInt.norm_natCast_eq_one_iff,Nat.coprime_two_right]
    exact t.odd)

@[no_expose] def half (t : Packet p) : ℤ_[p] := (half_exists t).choose

lemma half_mul (t : Packet p) : half t * 2 = 1 := (half_exists t).choose_spec

lemma half_add_self (t : Packet p) {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] (x : M) :
    half t • (x+x) = x := by
  rw [← two_smul ℤ_[p], ← mul_smul, half_mul, one_smul]

variable {t : Packet p} {ι : Type*} [Fintype ι]

def read (g : G) : H t →+ PMod p where
  toFun x := half t • x.raw g ∞ (pt 0)
  map_zero' := by simp
  map_add' _ _ := by simp [smul_add]

lemma double_read (g : G) (x : H t) :
    (2 : ℤ) • read g x = x.raw g ∞ (pt 0) := by
  simp only [read,AddMonoidHom.coe_mk,ZeroHom.coe_mk,two_smul,← smul_add,half_add_self]

lemma read_translate (g k : G) (x : H t) : read g (k • x) = read (g*k) x := rfl


theorem reconstruct (hk : Nice K) {d : ι → G} (hd : Reps K.sub large d)
    {x : H t} (hx : Fixed K x) :
    ∑ i, C t hk (read (d i) x) (probe (d i)) = x := by
  refine (Link.sum _ (fun i => C.link t hk (read (d i) x) (probe (d i)))).congr
    (link_cut .B x) ?_
  refine Partial.label_ext (Partial.sum _ (fun _ _ => Y_partial_right hk _ _))
    (partial_cut _ x) ?_
  intro g hg hl
  rw [V.sum_apply]
  obtain ⟨i,hi⟩ := hd.cover _ hg
  rw [Fintype.sum_eq_single i]
  · rw [Y_apply, X.count hk (hd.mem i) hg hl, _root_.ite_eq_left hi, double_read]
    change _ = res .B x.raw (edge g)
    rw [res_in _ hl.edge_in]
    exact (Raw.right_eq (H.fixed_raw.mpr hx) hi ∞ (pt 0)).symm
  · intro j hj
    rw [Y_apply, X.count hk (hd.mem j) hg hl, _root_.ite_eq_right (mt (fun h => hd.uniq h hi) hj),
      zero_smul]


/-- Divisibility at neat levels. -/
theorem divisible (hk : K ≤ neat) {x : H t} (hx : Fixed K x) :
    ∃ y, Fixed K y ∧ (p : ℕ) • y = x := by
  have hkc := nice_center hk
  obtain ⟨n,d,hd⟩ := K.center.reps ⊤
  choose z hz using fun i => PMod.nsmul_surjective p p.property.ne_zero (read (d i) x)
  exact ⟨∑ i, C t hkc (z i) (probe (d i)),
    Fixed.sum (fun _ _ => (C.fixed_right t hkc _ _).mono K.le_center), by
      simpa only [Finset.smul_sum,← V.nsmul_apply,← map_nsmul,hz] using
        reconstruct hkc hd (hx.center x.central)⟩


/-! ## Averaging -/

private lemma inverse_reps {f : ι → G} (hd : Deck K.sub f) :
    Reps K.sub hd.sub (fun i => (f i)⁻¹) where
  mem i := inv_mem (hd.reps.mem i)
  inj {i j} h := hd.inj (by simpa using coset_inv h (inv_mem (hd.normal i)))
  cover x hx := by
    obtain ⟨i,hi⟩ := hd.reps.cover _ (inv_mem hx)
    exact ⟨i,by simpa using coset_inv hi (hd.normal i)⟩

private lemma deck_reps {f : ι → G} (hd : Deck K.sub f) (hf : ∀ i, f i ∈ neat.sub) :
    ∃ n, ∃ d : Fin n → G,
      Reps K.sub large (fun i : ι × Fin n => d i.2 * (f i.1)⁻¹) := by
  have : (K.sub.subgroupOf large).FiniteIndex := by unfold large; infer_instance
  have : (hd.sub.subgroupOf large).FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := K.sub.subgroupOf large) (Subgroup.comap_mono hd.le_sub)
  obtain ⟨n,d,h⟩ := Reps.exists_fin hd.sub large
  exact ⟨_,d,(inverse_reps hd).trans h hd.le_sub (hd.sub_le.mpr
    ⟨level_large K,fun i => level_large neat (hf i)⟩)⟩

variable (t)

theorem average {f : ι → G} (hk : K ≤ neat) (hc : K.Centered)
    (hd : Deck K.sub f) (hf : ∀ i, f i ∈ neat.sub) :
    ∃ d : H t →+ H t, (∀ x, Fixed K (d x)) ∧
      ∀ x, Fixed K x → ∑ i, f i • d ((f i)⁻¹ • x) = x := by
  have hk' : Nice K := ⟨hk,hc⟩
  obtain ⟨n,d,h⟩ := deck_reps hd hf
  let b : H t →+ H t := {
    toFun x := ∑ j, C t hk' (read (d j) x) (probe (d j))
    map_zero' := by simp
    map_add' _ _ := by simp [Finset.sum_add_distrib]
  }
  refine ⟨b, fun x => Fixed.sum (fun _ _ => C.fixed_right t hk' _ _), ?_⟩
  intro x hx
  refine Eq.trans ?_ (reconstruct hk' h hx)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only [b, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hs := neat_safe (inv_mem (hf i))
  rw [read_translate,probe_shift _ hs,C.shift _ _ _ (inv_mem (hd.normal i)) hs,inv_inv]

end BSD.Modular.Auto.Cofree

end OAI.NumberTheory.BirchSwinnertonDyer
