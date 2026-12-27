module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tagged
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CalEcho
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CalSector


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField Filter
open Module (finrank)
open scoped Topology

variable {F K : Type} [Field F] [NumberField F] [Places F]
  [Field K] [NumberField K] {A : Type} {e : Axis} {X : Stock F A}

/-- Value functional for streaming arguments. -/
@[expose] public def Stock.profit (X : Stock F A) (e : Axis) (c : ℝ) : ℝ :=
  c * X.entropy e.val - X.height

namespace Harvest

section
variable (z : A → 𝓞 K) (g : K →ₐ[ℚ] F) {B : ℝ}

def Bound (B : ℝ) : Prop := ∀ a (v : IPlace F), v.abs (g (z a)) ≤ Real.exp B

def probe (h : Bound z g B) (e : Axis) (i : Band) : Sensor F A where
  I := Unit
  z _ a := g (z a)
  integral _ a v := v.abs_le_one ⟨_,IsIntegral.map g (z a).property⟩
  axis := e
  band _ := i
  certs b := Sensor.vanilla b (fun _ _ => B) (fun _ => h) (fun _ => 0)

lemma ceiling (h : Bound z g B) (e : Axis) (i : Band) :
    (probe z g h e i).ceiling ≤ (|B|+1) / i.a := by
  simp [Sensor.ceiling,Sensor.slack,Sensor.fee,Sensor.cert,probe,Sensor.vanilla,arch_const]
  rw [add_div]
  gcongr
  · rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (one_div_pos.mpr i.pos_b).le) (abs_nonneg _)
  · exact (one_div _).symm.le
end

variable [IsGalois ℚ F] {J : Type} [Fintype J] {f : Fleet F K J} {B c : ℝ}

namespace Fleet

lemma once {z : A → 𝓞 K} {g : K →ₐ[ℚ] F} (hc : 0 ≤ c) (h : Bound z g B) {i : Band}
    (many : f.Plenty c i) (r : X.Ready e)
    (tags : ∀ j, X.Tagged e (f.g j) (f.b j) (f.m j) z) :
    ∃ Y, X.Continues e Y ∧ Y.Ready e ∧ Y.Tagged e g i 1 z ∧
      X.profit e c ≤ Y.profit e c + (|B|+1) / i.a := by
  classical
  let s := probe z g h e i
  have : Subsingleton s.I := inferInstanceAs (Subsingleton Unit)
  refine ⟨X.install id s, X.continues_install id s, X.ready_install id s,
    Stock.tagged_install id s () (fun _ _ => rfl), ?_⟩
  let α := s.actMinus (X.installTariff id s) ()
  obtain ⟨V,picks,weight⟩ := many g
  let S := Finset.univ.biUnion V
  have adm := X.install_adm id s
  have gain : c * i.b * α ≤ ∑ v ∈ S, wf v * X.installGain id s v := by
    apply (mul_le_mul_of_nonneg_right weight (adm.actMinus_nonneg ())).trans
    rw [Finset.sum_biUnion (fun _ _ _ _ ne => picks.disjoint ne), Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun v m => ?_
    rw [mul_left_comm _ (wf v), mul_assoc (wf v)]
    apply mul_le_mul_of_nonneg_left _ (by unfold wf; positivity)
    obtain ⟨safe,eq,band⟩ := picks j v m
    obtain ⟨b,sub,big⟩ := band.between
    exact X.probe_gain id s v default () (mul_nonneg (Nat.cast_nonneg _) (Ink.logp_pos _).le)
      sub ((tags j).reach safe eq big)
  have ent : X.entropy e.val - (X.install id s).entropy e.val ≤ i.b * α :=
    X.entropy_install_single id s r ()
  have bill := (le_abs_self _).trans (adm.charge_le.trans (ceiling z g h e i))
  unfold Stock.profit
  linarith only [mul_le_mul_of_nonneg_left ent hc,bill,gain,X.height_install_le id s S]

lemma sweep {z : A → 𝓞 K} {g : K →ₐ[ℚ] F} (hc : 0 ≤ c) (h : Bound z g B)
    {R L s : ℝ} (hs : 1 < s) (hR : s < R)
    (many : ∀ i : Band, L ≤ i.a → i.b ≤ R * i.a → f.Plenty c i)
    (n : ℕ) (i : Band) (hi : L ≤ i.a) (endpt : i.b ≤ s^n * i.a)
    (r : X.Ready e) (tags : ∀ j, X.Tagged e (f.g j) (f.b j) (f.m j) z) :
    ∃ Y, X.Continues e Y ∧ Y.Ready e ∧ Y.Tagged e g i 1 z ∧
      X.profit e c ≤ Y.profit e c + n * ((|B|+1) / i.a) := by
  induction n generalizing X i with
  | zero =>
    rw [pow_zero,one_mul] at endpt
    exact (i.lt.not_ge endpt).elim
  | succ n ih =>
    rcases le_or_gt i.b (R * i.a) with le | gt
    · obtain ⟨Y,xy,ry,tag,val⟩ := once hc h (many i hi le) r tags
      refine ⟨Y,xy,ry,tag,val.trans (add_le_add le_rfl ?_)⟩
      have := i.pos
      exact le_mul_of_one_le_left (by positivity) (by simp)
    have l := lt_mul_of_one_lt_left i.pos hs
    have overlap := mul_lt_mul_of_pos_right hR i.pos
    let j : Band := ⟨i.a,R*i.a,i.pos,l.trans overlap⟩
    let k : Band := ⟨s*i.a,i.b,i.pos.trans l,overlap.trans gt⟩
    obtain ⟨Y,xy,ry,ty,vy⟩ := once hc h (many j hi le_rfl) r tags
    rw [pow_succ,mul_assoc] at endpt
    obtain ⟨Z,yz,rz,tz,vz⟩ := ih k (hi.trans l.le) endpt ry
      (fun t => (tags t).continues xy)
    refine ⟨Z,xy.trans yz,rz,(ty.continues yz).stitch tz le_rfl le_rfl overlap,
      vy.trans ((add_le_add vz le_rfl).trans ?_)⟩
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) i.pos l.le) (Nat.cast_nonneg _))) le_rfl

variable {L : Type} {x : L → A → 𝓞 K}

lemma jobs (hc : 0 ≤ c) (h : ∀ l (g : K →ₐ[ℚ] F), Bound (x l) g B)
    {R L₀ s : ℝ} (hs : 1 < s) (hR : s < R)
    (many : ∀ i : Band, L₀ ≤ i.a → i.b ≤ R * i.a → f.Plenty c i)
    (n : ℕ) (i : Band) (hi : L₀ ≤ i.a) (endpt : i.b ≤ s^n * i.a)
    (r : X.Ready e) (tags : ∀ j l, X.Tagged e (f.g j) (f.b j) (f.m j) (x l))
    (S : Finset (L × (K →ₐ[ℚ] F))) :
    ∃ Y, X.Continues e Y ∧ Y.Ready e ∧
      (∀ p ∈ S, Y.Tagged e p.2 i 1 (x p.1)) ∧
      X.profit e c ≤ Y.profit e c + S.card * (n * ((|B|+1) / i.a)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨_,.refl ..,r,by simp,by simp⟩
  | @insert p S notin ih =>
    obtain ⟨Y,xy,ry,ty,vy⟩ := ih
    obtain ⟨Z,yz,rz,tz,vz⟩ := sweep hc (h p.1 p.2) hs hR many n i hi endpt ry
      (fun j => (tags j p.1).continues xy)
    refine ⟨Z,xy.trans yz,rz,fun q m => ?_, ?_⟩
    · rcases Finset.mem_insert.mp m with rfl|m
      · exact tz
      · exact (ty q m).continues yz
    · rw [Finset.card_insert_of_notMem notin,Nat.cast_add,Nat.cast_one]
      linarith only [vy,vz]

end Fleet

/-! ## Final probe shell: all colors tagged at order one -/

namespace Finish

abbrev Ix (F : Type) [Field F] [NumberField F] := Module.Free.ChooseBasisIndex ℤ (𝓞 F)

def push (g : K →ₐ[ℚ] F) (a : 𝓞 K) : 𝓞 F := ⟨g a,IsIntegral.map g a.property⟩

def signal (g : K →ₐ[ℚ] F) (l : Ix F) (a : 𝓞 K) : 𝓞 ℚ :=
  ((RingOfIntegers.basis F).repr (push g a) l : ℤ)

omit [Places F] [IsGalois ℚ F] in
lemma separates (g : K →ₐ[ℚ] F) {a b : 𝓞 K}
    (h : ∀ l, signal g l a = signal g l b) : a = b := by
  have eq : push g a = push g b :=
    (RingOfIntegers.basis F).repr.injective (Finsupp.ext fun l => Int.cast_injective (h l))
  exact Subtype.ext (g.injective (congrArg Subtype.val eq))

lemma signal_tag (g : K →ₐ[ℚ] F) {z : A → 𝓞 K} {i : Band}
    (tags : ∀ u, X.Tagged e u i 1 z)
    (l : Ix F) :
    X.Tagged e (Algebra.ofId ℚ F) i 1 (fun a => signal g l (z a)) := by
  classical
  refine Stock.tagged_one_iff.mpr fun v P b bi => ?_
  let m := CPlus.embed v
  let u (τ : Gal(F/ℚ)) := τ.toAlgHom.comp g
  let d := (integralBasis F).traceDual l
  have expand (a : 𝓞 K) :
      Algebra.ofId ℚ F (signal g l a) = ∑ τ : Gal(F/ℚ), τ d * u τ a := by
    have eq := (integralBasis F).traceDual.traceDual_repr_apply (algebraMap _ _ (push g a)) l
    rw [Module.Basis.traceDual_traceDual,integralBasis_repr_apply,Algebra.traceForm_apply,
      mul_comm] at eq
    have eq' : (signal g l a : ℚ) = Algebra.trace ℚ F (d * g a) := by simpa [signal,push,d] using eq
    rw [eq']
    exact (trace_eq_sum_automorphisms _).trans (Finset.sum_congr rfl fun τ _ => map_mul τ _ _)
  have eq : (fun a => m (Algebra.ofId ℚ F (signal g l (z a)))) =
      ∑ τ : Gal(F/ℚ), m (τ d) • (fun a => m (u τ (z a))) := by
    funext a
    rw [expand,map_sum,Finset.sum_apply]
    simp only [map_mul,Pi.smul_apply,smul_eq_mul]
  erw [eq]
  rw [map_sum,map_sum]
  refine Finset.sum_eq_zero fun τ _ => ?_
  rw [map_smul,BandAlg.proj_smul,Stock.tagged_one_iff.mp (tags (u τ)) v P b bi,smul_zero]

variable {L : Type} [Finite L] {x : L → A → 𝓞 K}

lemma shift_cube [Finite A] (z : L → A → 𝓞 K) :
    ∃ (p : Nat.Primes) (t : 𝓞 K), ∀ j a,
      InCube (RingOfIntegers.basis K) p.val (z j a + t) := by
  let M := RingOfIntegers.basis K
  obtain ⟨N,bd⟩ := (Set.finite_range (fun s : L × A × Ix K =>
    (M.repr (z s.1 s.2.1) s.2.2).natAbs)).bddAbove
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (2*N+1)
  let t := M.equivFun.symm (fun _ => (N:ℤ))
  refine ⟨⟨p,prime⟩,t,fun j a l => ?_⟩
  have lo : (M.repr (z j a) l).natAbs ≤ N := bd ⟨(j,a,l),rfl⟩
  have eq : M.repr t l = N := by rw [← M.equivFun_apply]; exact congrFun (M.equivFun.apply_symm_apply _) l
  rw [map_add,Finsupp.add_apply,eq]
  unfold M at lo
  exact ⟨by omega,show _ < (p:ℤ) by omega⟩

lemma terminal [Finite A] (g : K →ₐ[ℚ] F) (e : Axis)
    (sep : Function.Injective (fun a j => x j a)) :
    ∃ p : Nat.Primes, ∀ (i : Band), i.b = p.val * i.a →
      ∀ X : Stock F A, (∀ j u, X.Tagged e u i 1 (x j)) → X.entropy e.val = 0 := by
  let z (k : L × Ix F) a := signal g k.2 (x k.1 a)
  obtain ⟨p,t,cube⟩ := shift_cube z
  let y k a := z k a + t
  have inj : Function.Injective (fun a k => y k a) := fun _ _ h =>
    sep (funext fun j => separates g (fun l => add_right_cancel (congrFun h (j,l))))
  refine ⟨p,fun i eq X tags => ?_⟩
  have yt (k) : X.Tagged e (Algebra.ofId ℚ F) i 1 (y k) :=
    (signal_tag g (tags k.1) k.2).add (.const t)
  have bound := Stock.sector_cap inj.injOn (by simp) (fun k a _ => cube k a)
    yt (.empty e) p.2.pos (by simp) eq.le
  apply le_antisymm _ (X.entropy_nonneg _)
  simpa [Band.len,eq,i.pos.ne'] using bound

end Finish

namespace Fleet

variable {L : Type} [Finite L] {x : L → A → 𝓞 K}

lemma bounded (F : Type) [Field F] [NumberField F] [Places F] [Finite A]
    (x : L → A → 𝓞 K) :
    ∃ B, ∀ j (g : K →ₐ[ℚ] F), Bound (x j) g B := by
  obtain ⟨B,h⟩ := (Set.finite_range (fun s : L × (K →ₐ[ℚ] F) × A × IPlace F =>
    s.2.2.2.abs (s.2.1 (x s.1 s.2.2.1)))).bddAbove
  exact ⟨B,fun j g a v => (h ⟨(j,g,a,v),rfl⟩).trans (by linarith [Real.add_one_le_exp B])⟩

lemma before [Finite A] (g : K →ₐ[ℚ] F) (hc : 0 ≤ c) (lt : c < f.rate)
    (sep : Function.Injective (fun a j => x j a))
    (r : X.Ready e) (tags : ∀ j l, X.Tagged e (f.g j) (f.b j) (f.m j) (x l)) :
    X.profit e c ≤ 0 := by
  obtain ⟨p,hp⟩ := Finish.terminal g e sep
  obtain ⟨B,hB⟩ := bounded F x
  obtain ⟨R,hR,L₀,many⟩ := f.plenty lt
  obtain ⟨s,hs,hs'⟩ := exists_between hR
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (p:ℝ) hs
  let : Fintype L := Fintype.ofFinite L
  let S : Finset (L × (K →ₐ[ℚ] F)) := Finset.univ
  have tend : Tendsto (fun t : ℝ => S.card * (n * ((|B|+1) / t))) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := |B|+1)).div_atTop tendsto_id)
      |>.const_mul (n:ℝ) |>.const_mul (S.card:ℝ))
  refine ge_of_tendsto tend ?_
  filter_upwards [eventually_ge_atTop L₀,eventually_gt_atTop 0] with t ht pos
  let i : Band := ⟨t,p.val*t,pos,lt_mul_of_one_lt_left pos (Ink.p_one_lt p)⟩
  obtain ⟨Y,_,_,yt,val⟩ := jobs hc hB hs hs' many n i ht
    (mul_le_mul_of_nonneg_right hn.le pos.le) r tags S
  have zero := hp i rfl Y (fun j u => yt (j,u) (Finset.mem_univ _))
  have cash : Y.profit e c ≤ 0 := by
    rw [Stock.profit,zero,mul_zero]
    exact sub_nonpos.mpr Y.height_nonneg
  exact val.trans (add_le_of_nonpos_left cash)

lemma finite [Finite A] (sep : Function.Injective (fun a j => x j a))
    (tags : ∀ j l, X.Tagged e (f.g j) (f.b j) (f.m j) (x l)) :
    f.rate * X.entropy e.val ≤ X.height := by
  cases isEmpty_or_nonempty J
  · simp [rate,X.height_nonneg]
  obtain ⟨j⟩ := ‹Nonempty J›
  have lim : Tendsto (fun s => s * X.entropy e.val) (𝓝[<] f.rate) (𝓝 _) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rcases le_total s 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (X.entropy_nonneg _)).trans X.height_nonneg
  rw [← X.entropy_promote e]
  exact (sub_nonpos.mp (before (f.g j) h hs sep (X.ready_promote e)
    (fun j l => (tags j l).continues (X.continues_promote e)))).trans (X.height_promote e)

lemma arbitrary (sep : X.values.InjOn (fun a j => x j a))
    (tags : ∀ j l, X.Tagged e (f.g j) (f.b j) (f.m j) (x l)) :
    f.rate * X.entropy e.val ≤ X.height := by
  have := Set.nonempty_coe_sort.mpr X.nonempty_values
  let := X.finite_values.fintype
  let r : A → X.values := Function.invFun Subtype.val
  have eq (a) (m : a ∈ X.values) : (r a).val = a :=
    congrArg Subtype.val (Function.leftInverse_invFun Subtype.val_injective (⟨a,m⟩ : X.values))
  have inj : X.values.InjOn r := fun a ma b mb h => by rw [← eq a ma,h,eq b mb]
  rw [← X.entropy_map_eq r inj, ← X.height_map_eq r inj]
  refine finite (x := fun l a => x l a.val) (fun a b h => Subtype.ext (sep a.2 b.2 h)) ?_
  intro j l
  rw [Stock.tagged_map]
  exact (tags j l).congr (fun _ m => congrArg _ (eq _ m).symm)

end Fleet
end Harvest

namespace Stock

variable [IsGalois ℚ F] {J L : Type} [Finite L] {x : L → A → 𝓞 K}

/-- Harvest inequality, with tuple of tagged signals deciding the symbol. -/
public theorem harvest (S : Finset J) {g : J → K →ₐ[ℚ] F} {b : J → Band} {m : J → ℕ}
    (sep : X.values.InjOn (fun a l => x l a))
    (disj : (S : Set J).PairwiseDisjoint (fun j => (b j).range))
    (tag : ∀ j ∈ S, ∀ l, X.Tagged e (g j) (b j) (m j) (x l)) :
    (∑ j ∈ S, m j * (b j).mass) / finrank ℚ K * X.entropy e.val ≤ X.height := by
  let f : Harvest.Fleet F K S :=
    ⟨fun j => b j,fun j => m j,fun j => g j,
      fun j k ne => disj j.2 k.2 (mt Subtype.ext ne)⟩
  rw [← Finset.sum_attach]
  exact Harvest.Fleet.arbitrary (f := f) sep (fun j => tag j j.2)

public theorem harvest_band {g : K →ₐ[ℚ] F} {b : Band} {m : ℕ}
    (sep : X.values.InjOn (fun a l => x l a))
    (tag : ∀ l, X.Tagged e g b m (x l)) :
    m * b.mass / finrank ℚ K * X.entropy e.val ≤ X.height := by
  simpa using harvest {()} (g := fun _ => g) (b := fun _ => b) (m := fun _ => m)
    sep (fun _ _ _ _ h => (h rfl).elim) (fun _ _ => tag)

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
