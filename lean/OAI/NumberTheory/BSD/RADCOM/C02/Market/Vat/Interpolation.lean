module
public import OAI.NumberTheory.RankCircuits.Aero.Return

/-!
# Zero-size sensors: no chopping necessary

Adds a zero-size case to RC Aero.Return. The two legs coincide, and
debit vanishes. At fixed replication n>0, pick a packet option with
positive cut; its (j,0)-rows give monomials on the reading tuples.
By interpolation, finitely many such rows give recovery of the full
stamp at vanishing fee, and hence of the replicated raw lens.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero
open Filter Topology

open scoped Classical
open MvPolynomial

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}

private lemma spike {I : Type} [Finite β] {x : β → I → L} (hx : Function.Injective x) (b : β) :
    ∃ f : MvPolynomial I L, ∀ c, eval (x c) f = if c = b then 1 else 0 := by
  let := Fintype.ofFinite β
  have single (c : {c // c ≠ b}) :
      ∃ f : MvPolynomial I L, eval (x b) f = 1 ∧ eval (x c) f = 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hx.ne (Ne.symm c.property))
    have g := sub_ne_zero.mpr hi
    exact ⟨(X i - C (x c i)) * C ((x b i - x c i)⁻¹), by simp [g]⟩
  choose f one zero using single
  refine ⟨∏ c, f c, fun c => ?_⟩
  rw [map_prod]
  split
  · subst c; simp [one]
  · rename_i h
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨c,h⟩ : {c // c ≠ b})) (zero _)

open Bose
variable (d : Aero.Inner K L) (p : S.Site)

variable [Finite α]

private lemma wave_recovery (r : d.Rep S) {ε u : ℝ} (hε : 0 < ε) (hu : 0 < u) (f : α → L) :
    ∀ᶠ i in r.f, ∀ v,
      stamp (d.market i) p (fun a : Fin n → α => f ∘ a) ≤
        wave (d.market i) p p (u*i.t) v f + coin ε := by
  let g (a : Fin n → α) := f ∘ a
  choose A hA using spike (β:=Set.range g) Subtype.val_injective
  have temp : Tendsto (fun i => (i.t:ℝ)) r.f atTop :=
    tendsto_natCast_atTop_atTop.comp r.good.temp
  have grow := temp.const_mul_atTop hu
  have bounds : ∀ᶠ i in r.f, ∀ b j, j ∈ (A b).support →
      weight j ≤ u*i.t ∧ Real.log (d.w i ((A b).coeff j)) ≤ ε := by
    simp only [d.log_w]
    exact eventually_all.mpr fun b => (eventually_all_finset _).mpr fun j _ =>
      (grow.eventually (eventually_ge_atTop _)).and
        ((tendsto_const_nhds.div_atTop temp).eventually_le_const hε)
  filter_upwards [bounds] with i h v
  let row (b) (j) : Batch n (u*i.t) :=
    if hj : j ∈ (A b).support then ⟨j, le_max_of_le_right (h b j hj).1⟩ else 0
  rw [wave, post, ← mint_bonus]
  refine via (Device.here_le_sum (s:=p)
    ⟨fun _ _ _ => Iff.rfl⟩ ⟨?_⟩
    (fun b j => (row b j, 0)) (fun b j => (A b).coeff j) (fun b => (A b).support) ?_ ?_)
  · exact fun _ _ _ => ⟨fun h e => Prod.ext (h.1 e) (h.2 e),
      fun h => ⟨fun e => congrArg Prod.fst (h e), fun e => congrArg Prod.snd (h e)⟩⟩
  · intro b; funext a
    rw [Finset.sum_apply]
    refine (hA b (Set.rangeFactorization g a)).symm.trans ?_
    rw [eval_eq']
    apply Finset.sum_congr rfl
    intro j hj
    change _ = _ * brick (g a) (row b j) 0
    simp only [row,dite_eq_left hj]
    simp [brick,cell]
  · intro b j hj _
    change 0 + _ ≤ 0 + _
    exact add_le_add le_rfl (h b j hj).2

private lemma hunt_direct {R : Type} {P : Market R L}
    {s} {x y : Ledger P α} {X} {a b : ℝ}
    (hx : Here s x) (hy : Here s y) (h : y ∈ X)
    (upper : y ≤ x + coin b) (lower : x ≤ y + coin a) : Hunt s x X a := by
  refine ⟨hx, ?_⟩
  intro z _ r e
  refine ⟨_,h,hy,?_⟩
  have hi := cost_mono (add_le_add (le_refl z) upper)
  rw [← add_assoc,cost_coin,e,← EReal.coe_add] at hi
  have lo := cost_mono (add_le_add (le_refl z) lower)
  rw [e,← add_assoc,cost_coin] at lo
  generalize cost (z + y) = u at *
  induction u
  · simp at lo
  · exact ⟨_,rfl,by simpa only [← EReal.coe_add,EReal.coe_le_coe_iff] using lo⟩
  · exact (EReal.coe_ne_top _ (top_unique hi)).elim

lemma returns_zero_sensor [Nonempty α] (M : Mesh) {z : Sensor K α} (hz : z.size = 0) :
    d.Returns M (Config.sensor (S:=S) z) := by
  filter_upwards [eventually_finset_mem_atTop (S.core z.plus),
    eventually_finset_mem_atTop (S.core z.minus)] with s hp hq ε hε
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn r
  let o : Pick n := some (⟨0,hn⟩,⟨0,hn⟩)
  have ho : 0 < cutP (M.step z) o := by simpa [cutP,o,cut] using M.step_pos z
  let f (a) := d.σ (z.read a)
  filter_upwards [wave_recovery (n:=n) d (S.core z.plus) r (show 0 < n*ε by positivity) ho f] with i h
  rw [Inner.raw_sensor, boxes_sensor]
  refine hunt_direct ?_ ?_ (Set.mem_range_self o) (d.packet_upper i M hz.ge o) ?_
  · exact ⟨_,d.mint_block i z n, Aero.Inner.pair_supp hp hq⟩
  · exact Here.add ⟨_,rfl,Aero.Inner.pair_supp hp hq⟩ (here_coin _)
  · have eq : z.minus = z.plus := by simp [Sensor.minus, Sensor.plus,hz]
    simp only [packet, debit, eq, sub_self, zero_mul, neg_zero, map_zero, add_zero]
    apply le_trans _ (h _)
    refine (repeatBy_le (d.lens_le i hz.ge)).trans ?_
    rw [repeatBy_stamp]
    exact stamp_mono _ (fun a b e => funext fun j =>
      Subtype.ext (d.σ.injective (congrFun e j)))

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
