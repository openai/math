module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Open
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ContactDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Filling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Measure


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj M ⥤ D} [Q.Additive] {c : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}

local notation "T" => Twist I (RefinedPole p) Seam

namespace Layer

variable (L : Layer n Q c X x y)

open Cyc Topology
lemma cuts {E : Cut Seam} (hE : E.val.Compact) (w s) :
    Cuts (L.contact hE w s) n (cap p w) :=
  ⟨L.p_mem ..,L.cap_mem ..⟩

variable {h k : EdgeProfile p} {E : Cut Seam}

lemma falls_rank {A : Chart p} (hh : A.Stable h) (e : Strict h k)
    {hE : E.val.Compact} {s w}
    {u : ℕ → Sample p} (hu : Tendsto u atTop (A.sampling h))
    (hr : ∀ t, Tendsto (fun j => L.rank hE w t (L.crop s (A.P false (u j)))) atTop (𝓝 0)) :
    Falls (L.contact hE w s) k := by
  intro B hk
  obtain ⟨P,hP,R,hR,g⟩ := eventually_prod_iff.mp
    (Chart.interlace.{0} hh hk e n (cap p w))
  have c := L.cuts hE w s
  let f := Ideal.Quotient.mk (L.contact hE w s)
  filter_upwards [hR] with a ha i
  rw [L.contact_iff]
  intro t
  refine le_antisymm (ge_of_tendsto (hr t) ?_) (L.rank_nonneg ..)
  filter_upwards [hu.eventually hP] with j hj
  apply L.lower
  rw [Chart.P,Chart.P,Chart.map_product,Chart.map_product]
  exact g hj ha _ ((amb p).map f) c.zeroP c.zeroX false i

variable {s : Set (Pair p)}

private lemma rank_partition {hE : E.val.Compact} {w t a} {c₁ : ℝ}
    {ι : Type} [Fintype ι] (f : Pair p → ι)
    (mf : ∀ i, MeasurableSet {z | f z = i}) (ms : MeasurableSet s)
    (h : ∀ i, ∀ u ⊆ s, MeasurableSet u → (∀ z ∈ u, f z = i) →
      L.rank hE w t (L.crop u a) ≤ c₁ * L.rank hE w t (L.proj u)) :
    L.rank hE w t (L.crop s a) ≤ c₁ * L.rank hE w t (L.proj s) := by
  let U i := s ∩ {z | f z = i}
  have m i : MeasurableSet (U i) := ms.inter (mf i)
  have d : Pairwise (Function.onFun Disjoint U) := fun _ _ ne =>
    Set.disjoint_left.mpr fun _ x y => ne (x.2.symm.trans y.2)
  have e : s = ⋃ i ∈ Finset.univ, U i := by ext; simp [U]
  have ea : L.rank hE w t (L.proj s) = ∑ i, L.rank hE w t (L.proj (U i)) := by
    rw [e]
    exact (L.proj.map (L.echo hE w t)).size_obj_biUnion_finset m d _
  rw [ea,Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum fun i _ =>
    h i (U i) Set.inter_subset_left (m i) (fun _ hz => hz.2))
  have ec : L.crop s a = ∑ i, L.crop (U i) a := by
    simp only [crop_eq]
    rw [e,Events.biUnion_finset _ _ (fun i _ => m i) (fun _ _ _ _ ne => d ne), Finset.mul_sum]
  rw [ec, rank,map_sum,End.coeHom_sum]
  exact rk_sum_le ..

end Layer
open Cyc Topology
private lemma specialize_dvd (A : Chart p) (u : Sample p) (v : WeilGroup p)
    (J : Ideal (Bi p)) (hp : (p : Bi p) ∈ J)
    (hs : (amb p).x (AInf.teich (A.specialized u v)) ∈ J) :
    Ideal.Quotient.mk J (A.factor (amb p) false u.n v) ∣ Ideal.Quotient.mk J (A.P false u) := by
  let D := (amb p).map (Ideal.Quotient.mk J)
  have hz : (p : Bi p ⧸ J) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have h : modp D.x hz (A.specialized u v) = 0 := by
    rw [modp_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hs
  rw [Chart.P,Chart.map_factor,Chart.map_product]
  change A.factor D false u.n v ∣ A.product D false u
  rw [← sub_zero (A.product ..),← h,Chart.specialized,map_mp,Chart.product]
  generalize u.labels = l
  induction l using Multiset.induction with
  | empty => simp
  | cons w _ ih =>
    rw [mp_cons,mp_cons]
    refine dvd_mul_sub_mul ?_ ih
    rw [map_sub,A.factor_eq D false hz _ w,A.factor_eq D false hz _ v,sub_sub_sub_cancel_right]

namespace Layer

variable (L : Layer 1 Q c X x y) (xy : Twins x y)
variable {k : EdgeProfile p} {E : Cut Seam} {s : Set (Pair p)}

structure Sharp : Prop where
  clean : CleanContact L.S p xy
  matched : L.Matched
  adj : L.A.Adjugate L.S L.ne

private lemma charge (A : Chart p) (hE : E.val.Compact) (ms : MeasurableSet s)
    (u : Sample p) (v : WeilGroup p) (w : NNReal)
    (a : TiltInt p) (j : ℤ) (r : ℝ) (hr : 0 < r)
    (time : ∀ z ∈ s, r ≤ Real.exp (-z.1.time))
    (big : ↑((w : ℝ) / r) ≤ Cyc.v (A.specialized u v))
    (eq : root u.n A.t = (TiltInt.phi ^ j) a) (t) :
    L.rank hE w t (L.crop s (A.P false u)) ≤
      L.rank hE w t (L.A.jumpDiff x y a v j * L.proj s) := by
  have pp : (p : Bi p) ∈ L.contact hE w s := by simpa using (L.cuts hE w s).1
  have ed : L.bi (A.factor (amb p) false u.n v) = L.A.jumpDiff x y a v j := by
    have ev : v.hatTilt ((TiltInt.phi ^ j) a) = (TiltInt.phi ^ j) (v.hatTilt a) := by
      simpa only [root, neg_neg] using hat_root v (-j) a
    rw [Chart.factor, Chart.input, _root_.ite_eq_right (by decide), eq, ev, map_sub,L.bi_y,L.bi_x]
    rfl
  rw [← ed, ← crop_eq]
  apply L.lower
  apply specialize_dvd _ _ _ _ pp
  refine L.spends _ ms .fst w killed_x _ (.of_forall fun z hz => le_trans ?_ big)
  rw [WithTop.coe_le_coe,Phase.delta,mul_comm (Phase.period p),
    mul_div_mul_right _ _ (Phase.period_pos p).ne']
  gcongr
  exact time z hz

private lemma color_mem {K : Level} {i : K.G} {a}
    (h : a ∈ tsupport (shard E K i).val) : K.res a.g = i := by
  have hc : IsClosed {a : TimeAxis | K.res a.g = i} :=
    isClosed_eq (K.continuous_res.comp TimeType.continuous_g) continuous_const
  apply closure_minimal _ hc h
  intro t ht
  change K.res t.g = i
  by_contra! ne
  exact ht (by rw [shard_apply,_root_.ite_eq_right ne])

private noncomputable def colors (K : Level) (z : Pair p) :=
  (K.res z.1.rep.g, K.res z.2.rep.g)

private lemma m_colors (K : Level) (i) :
    MeasurableSet {z : Pair p | colors K z = i} := by
  have c : Continuous (fun a : TimeAxis => K.res a.g) :=
    K.continuous_res.comp TimeType.continuous_g
  have h : Measurable (fun q : Phase p => K.res q.rep.g) :=
    c.measurable.comp Phase.measurable_rep
  exact (measurableSet_singleton _).preimage
    ((h.comp measurable_fst).prodMk (h.comp measurable_snd))

variable {d : ℤ} {r : ℝ}

private def decay (p : Nat.Primes) (C : ℝ) (j : ℤ) (w : NNReal) :=
  C * Real.exp (-((p.val:ℝ)^j) / (C * (1 + w)))

private lemma per_shard (hs : L.Sharp xy) (A : Chart p)
    (hE : E.val.Compact) {b : ℝ} (bound : ∀ t, E.val t ≤ b)
    (ms : MeasurableSet s) (hr : 0 < r)
    (time : ∀ z ∈ s, r ≤ Real.exp (-z.1.time))
    (avoid : ∀ z ∈ s, Avoid E z (k.support)ᶜ) (hd : k.OnDegree d) :
    ∃ C, 0 < C ∧ ∃ K₀, ∀ K : Level, K₀ ≤ K →
      ∀ (a : TiltInt p), ViaLevel a K → ∀ (j : ℤ) (w : NNReal) (u : Sample p),
      root u.n A.t = (TiltInt.phi ^ j) a →
      (∀ v ∈ k.support, ↑((w : ℝ)/r) ≤ Cyc.v (A.specialized u v)) →
      ∀ (i : K.G) t, L.rank (compact_shard hE i) w t (L.crop s (A.P false u)) ≤
        decay p C j w * L.rank (compact_shard hE i) w t (L.proj s) := by
  obtain ⟨B,hB⟩ := show E.val.Compact from hE
  obtain ⟨C,hC,K₀,adj⟩ := hs.adj (max b B) d
  refine ⟨C,zero_lt_one.trans_le hC,K₀,?_⟩
  intro K hK a via j w u eq big i t
  apply L.rank_partition (colors K) (m_colors K) ms
  intro key s' sub m col
  by_cases match' : ∃ z ∈ s', ∃ v, Phase.label z v ∈ tsupport (shard E K i).val
  · obtain ⟨z,hz,v,hv⟩ := match'
    have hi := shard_le (E := E) i
    have mem : v ∈ k.support :=
      by_contra fun ne => avoid z (sub hz) v ne (support_mono hi hv)
    apply (L.charge A _ m u v w a j r hr (fun z h => time z (sub h)) (big v mem) eq t).trans
    refine adj K hK _ (compact_shard hE i)
      (fun t => (hi t).trans ((bound t).trans (le_max_left ..)))
      (fun t ht => (hB t (ht.trans_le (hi t)).ne').trans (le_max_right ..))
      z.1.rep.g z.2.rep.g v (hd v mem) ?_ s' ?_ a via j w t (L.live (compact_shard hE i) w)
    · intro t ht
      have e := color_mem hv
      rw [Phase.label_g,div_eq_mul_inv] at e
      exact (color_mem (subset_tsupport _ ht.ne')).trans e.symm
    · exact .of_forall fun z' hz' =>
        Prod.mk.inj ((col z' hz').trans (col z hz).symm)
  · have h : L.echo (compact_shard hE i) w t (L.proj s') = 0 :=
      (L.hear _ (L.regular _ _) _).mp
        (hs.matched (compact_shard hE i) w m (.of_forall fun _ hz _ hv => match' ⟨_,hz,_,hv⟩)) t
    rw [(L.rank_zero ..).mpr h,mul_zero]
    apply le_of_eq
    rw [L.rank_zero,crop_eq,map_mul,h,mul_zero]

private lemma bound_all (hs : L.Sharp xy) (hE : E.val.Compact) {K : Level} {w d : NNReal}
    (ht : Toll (RefinedPole p) p x y E K d) {t a e} {c₁ : ℝ} (hc : 0 ≤ c₁)
    (h : ∀ i : K.G, L.rank (compact_shard hE i) (w+d) t a ≤
      c₁ * L.rank (compact_shard hE i) (w+d) t e) :
    L.rank hE w t a ≤ c₁ * (↑(w+d : NNReal) : ℝ) * (c * Real.log p.val * mass (rev E.val)) := by
  have := L.setting.left
  have := L.setting.right
  have hi (i : K.G) :
      L.rank (compact_shard hE i) (w+d) t a ≤
      c₁ * (c * ((↑(w+d : NNReal) : ℝ) * Real.log p.val)) * mass (rev (shard E K i).val) := by
    rw [mul_assoc, ← hs.clean.length (compact_shard hE i) _ t]
    exact (h i).trans (mul_le_mul_of_nonneg_left (rk_le_len_source _) hc)
  apply (rank_sum_shard L.S xy hs.clean hE ht (L.live hE)
    (fun i => L.live (compact_shard hE i) _) a t).trans
  apply (Finset.sum_le_sum (fun i _ => hi i)).trans
  let f : Cut Seam →+ Seam := ⟨⟨fun s => s.val,rfl⟩,fun _ _ => rfl⟩
  have hsum : ∑ i : K.G, (shard E K i).val = E.val :=
    (map_sum f _ _).symm.trans (congrArg f sum_shard)
  rw [← Finset.mul_sum, ← map_sum, ← map_sum,hsum]
  exact le_of_eq (by ring)

variable {a b : ℝ}

private lemma single_strict (hs : L.Sharp xy)
    (hE : E.val.Compact) (w : NNReal) (ms : MeasurableSet s)
    (hb : 0 ≤ b) (bound : ∀ t, E.val t ≤ b) (hr : 0 < r)
    (time : ∀ z ∈ s, r ≤ Real.exp (-z.1.time))
    (avoid : ∀ z ∈ s, Avoid E z (k.support)ᶜ)
    (hd : k.OnDegree d) (ha : 0 ≤ a)
    (height : ∀ v ∈ k.support, k v = a) (big : b < a * r)
    {k' : EdgeProfile p} (st : Strict k k') :
    Falls (L.contact hE w s) k' := by
  obtain ⟨A,hA⟩ := (Chart.stable_profile k).exists
  obtain ⟨C,hC,K₀,est⟩ := L.per_shard xy hs A hE bound ms hr time avoid hd
  obtain ⟨K,hK,toll,approx⟩ := ((eventually_ge_atTop K₀).and
    ((toll_cyclo (RefinedPole p) p L.ne hE hb bound).and A.approx_integer)).exists
  obtain ⟨M₀,g,hg,ht⟩ := toll
  obtain ⟨u,N,hu,hN,gap,debt,lim⟩ := A.balance hd ha height hA hb hr big
    (fun n => w+g n) (M := w+M₀) (fun n => by rw [NNReal.coe_add,hg]; ring)
  apply L.falls_rank hA st hu
  intro t
  have htend := (lim C hC).mul_const (c * Real.log p.val * mass (rev E.val))
  rw [zero_mul] at htend
  refine squeeze_zero' (.of_forall fun _ => L.rank_nonneg ..) ?_ htend
  filter_upwards [hN.eventually approx, debt] with j via dj
  have dj' : 0 ≤ decay p C j (w + g (N j)) := by unfold decay; positivity
  have e := est _ (hK.trans (K.le_cycloTower p (N j))) _ via j _ (u j)
    (by rw [root,← gap j,zpow_add,RingAut.mul_apply]) dj
  have h := L.bound_all xy hs hE (ht (N j)) dj' (fun i => e i t)
  rw [decay,zpow_natCast] at h
  exact h

/-- Single-height contact estimate in the event, mod p. -/
theorem single_height (hs : L.Sharp xy)
    (hE : E.val.Compact) (w : NNReal) (ms : MeasurableSet s)
    (hb : 0 ≤ b) (bound : ∀ t, E.val t ≤ b) (hr : 0 < r)
    (time : ∀ z ∈ s, r ≤ Real.exp (-z.1.time))
    (avoid : ∀ z ∈ s, Avoid E z (k.support)ᶜ)
    (hd : k.OnDegree d)
    (height : ∀ v ∈ k.support, k v = a) (big : b < a * r) :
    Falls (L.contact hE w s) k := by
  have g : ∀ᶠ t : ℝ in 𝓝[<] 1, b < (t * a) * r :=
    ((continuousAt_id.mul continuousAt_const).mul continuousAt_const).continuousWithinAt
      (lt_mem_nhds (by simpa using big))
  obtain ⟨t,big',st,ht⟩ := (g.and ((ev_strict k).and
    (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)))).exists
  have e := k.support_scale ht
  refine L.single_strict xy hs hE w ms hb bound hr time ?_ (d := d) ?_ ?_ ?_ big' st
  · rwa [e]
  · intro v hv; exact hd v (e ▸ hv)
  · exact (pos_of_mul_pos_left (hb.trans_lt big') hr.le).le
  · intro v hv
    rw [k.scale_apply ht.le,height v (e ▸ hv)]

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
