module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Refine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.RealImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Uniform

/-!
# Counting the summands
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory BSD.P2 Probe

open Stone Privacy Vol Real

variable {R : Realization} {U V : R.sat.C} {k : ℕ} {X : R.Rect}

theorem via_op {x y : G R U} (hx : through X x)
    {z : (R.V X).arch.obj U} (hz : forgetBox R X z = realize x)
    (h : Via X x k y) :
    through X y ∧ ∃ f : (R.V X).arch ⟶ (R.V X).arch,
      forgetBox R X (f.hom z) = realize y ∧
      ∀ t, 0 ≤ t → ocost f (k*(t+k+X.volume+2)) ≤ decay t := by
  induction h with
  | start => exact ⟨hx,𝟙 _,hz,fun _ _ => by simp [ocost_id _ le_rfl]⟩
  | @next k y _ d hd I ih =>
    obtain ⟨hy,f,e,hf⟩ := ih
    have o : Based d X := hd
    refine ⟨?_,f ≫ o.proj I,o.proj_nom I hy e, fun t ht => ?_⟩
    · rw [← o.full] at hy ⊢
      exact (sp R).project_mem_full I hy
    · refine le_trans (ocost_mono _ ?_) ((ocost_comp ..).trans <|
        (add_le_add (hf (t+1) (by positivity)) (o.proj_cost I (r:=X.volume)
          (by linarith [add_one_le_exp X.volume]) (t+1))).trans (decay_twice t))
      push_cast
      linarith

def Bdd (x : G R U) (s : ℝ) := R.q.up.Rball s (realize x)

theorem Bdd.res {x : G R U} {s} (h : Bdd x s) (a : V ⟶ U) :
    Bdd ((G R).res a x) s := by
  rw [Bdd,← realize.natural]
  exact (R.q.up.Rball s).res a h

theorem Bdd.loc {x : G R U} {s} (h : Bdd x s) (hs : 0 ≤ s) :
    Loc fun a => ∃ y, SmallLabel y s ∧ cls y = (G R).res a x := by
  change ((R.q.up.Rball s).preimage _).has x at h
  rw [realize,Wι_ball,ibox,box_apply (Set.nonempty_Icc.mpr (by positivity))] at h
  exact h.mono fun _ ⟨y,_,hy,e⟩ => ⟨y,fun u => by
    rw [abs_of_nonneg (by exact_mod_cast (hy u).1)]
    exact le_trans (by exact_mod_cast (hy u).2) (Nat.floor_le hs),e⟩

theorem bdd_iff {x : G R U} {z} (hz : forgetBox R X z = realize x) (s : ℝ) :
    Bdd x s ↔ (R.V X).arch.ball s z := by
  rw [Bdd,← hz,show (R.V X).arch.ball _ = _ from R.V_ball X s]
  rfl

variable {ι : Type} [Fintype ι]

theorem via_many {x : G R U} (hx : through X x) {w : L R U} (he : cls w = x) (hb : SmallLabel w 1)
    {y : ι → G R U} (h : ∀ i, Via X x k (y i)) {r n : ℝ}
    (hr : (Fintype.card ι : ℝ) ≤ exp r) (ht : 0 ≤ r+n+1) :
    cost (fun a => ∀ i, Bdd ((G R).res a (y i)) (exp (k*(r+n+1+k+X.volume+2)+1))) < decay n := by
  obtain ⟨z,e⟩ := ((rGroup R X).part_apply _).mp hx.realize
  have hz : (R.V X).arch.ball (exp 1) z := by
    rw [← he,realize_cls] at e
    simpa [zero_add] using ball (s:=0) e (fun u => by rw [exp_zero]; exact hb u)
  refine lt_of_le_of_lt (cost_all _ (fun _ => decay (r+n+1))
    (fun i _ _ a b p => by rw [Pre.res_comp]; exact p.res b) (fun i _ a => ?_)) ?_
  swap
  · rw [tsum_fintype, Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
    unfold decay
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (exp_pos _)]
    exact (mul_le_mul_of_nonneg_right hr (exp_pos _).le).trans_lt (by
      rw [← exp_add,exp_lt_exp]; linarith)
  · obtain ⟨_,f,hf,hc⟩ := via_op hx e (h i)
    refine le_trans ?_ ((Ban.cost_le_ocost_scaled f _ (exp_pos _) (((R.V X).arch.ball (exp 1)).res a hz)).trans (hc _ ht))
    rw [← exp_add]
    refine cost_mono fun b hp => (bdd_iff ?_ _).mpr hp
    rw [← f.hom.natural,← (forgetBox R X).natural,← (forgetBox R X).natural,hf,← realize.natural,
      Pre.res_comp]

theorem small_correct {x : L R U} {y : ι → L R U} {s r : ℝ}
    (hx : SmallLabel x 1) (hy : ∀ i, SmallLabel (y i) (exp s))
    (hr : (Fintype.card ι : ℝ) ≤ exp r) (hs : 0 ≤ s)
    (i₀ i : ι) :
    SmallLabel (correct x y i₀ i) (exp (r+s+2)) := by
  have := (⟨i⟩ : Nonempty ι)
  have rp := (show (1:ℝ) ≤ Fintype.card ι by exact_mod_cast Fintype.card_pos).trans hr
  have e : exp s ≤ exp (r+s) := by rw [exp_add]; exact le_mul_of_one_le_left (exp_pos _).le rp
  have b := (add_le_add (exp_twice (r+s)) (exp_twice (r+s))).trans (exp_twice _)
  rw [show r+s+1+1=r+s+2 by ring] at b
  intro u
  have hsum : |(↑((∑ j, y j) u) : ℝ)| ≤ exp (r+s) := by
    let f : L R U →+ ℤ := ⟨⟨fun x => x u,rfl⟩,fun _ _ => rfl⟩
    rw [show (∑ j, y j) u = _ from map_sum f y _,Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun j _ => hy j u)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,exp_add]
    exact mul_le_mul_of_nonneg_right hr (exp_pos _).le
  rw [correct]
  split
  · change |(↑(y i u + (x u - (∑ j, y j) u)) : ℝ)| ≤ _
    rw [Int.cast_add,Int.cast_sub]
    exact (abs_add_le _ _).trans ((add_le_add ((hy i u).trans e)
      ((abs_sub _ _).trans (add_le_add (((hx u).trans (one_le_exp hs)).trans e) hsum))).trans
      (by linarith [exp_pos (r+s)]))
  · rw [add_zero]
    linarith [hy i u, exp_pos (r+s)]

private theorem affordable {p q : {V : R.sat.C} → (V ⟶ U) → Prop} {r}
    (hp : cost p < r) (hq : R.sat.k.quiet U → p (𝟙 U))
    (h : ∀ ⦃V⦄ (a : V ⟶ U), p a → Loc fun b => q (b ≫ a)) :
    ∃ V, ∃ a : V ⟶ U, R.sat.loss a ≤ r ∧ (R.sat.k.quiet U → IsIso a) ∧ q a := by
  by_cases hu : R.sat.k.quiet U
  · refine ⟨_,𝟙 U, by simp, fun _ => inferInstance, ?_⟩
    simpa using (h (𝟙 U) (hq hu)).now_quiet hu
  have : cost q < r :=
    ((cost_bind p fun a ha => (h a ha).cost_zero.le).trans_eq (add_zero _)).trans_lt hp
  obtain ⟨_,a,t,l⟩ := get_of_cost_lt this
  exact ⟨_,a,l.le,(hu · |>.elim),t⟩


/-- Strip ternary layers. -/
theorem layers {x : L R U} (hx : through X (cls x)) (m : ℕ)
    (hs : SmallLabel x m) :
    ∃ y : Fin m → L R U, ∑ i, y i = x ∧
      ∀ i, through X (cls (y i)) ∧ SmallLabel (y i) 1 := by
  induction m generalizing x with
  | zero =>
    refine ⟨fun _ => 0, ?_, Fin.elim0⟩
    rw [Finset.sum_const_zero]
    ext u
    symm
    simpa using hs u
  | succ m ih =>
    let y : L R U := x.map fun i => min 1 (max (-1) i)
    have hi u : |x u| ≤ (m:ℤ) + 1 := by exact_mod_cast hs u
    have e u : y u = min 1 (max (-1) (x u)) := rfl
    have hy : through X (cls y) := by
      rw [through_cls] at hx ⊢
      intro u v h; rw [e,e,hx u v h]
    have sm : SmallLabel (x-y) m := fun u => by
      have := abs_le.mp (hi u)
      have : |x u - y u| ≤ (m:ℤ) := by rw [abs_le,e]; omega
      exact_mod_cast this
    obtain ⟨z,hz,k⟩ := ih (by rw [map_sub]; exact (Z R X).isGroup_part.sub hx hy) sm
    refine ⟨Fin.cons y z,by simp [Fin.sum_univ_succ,hz],?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨hy,fun u => ?_⟩
      have : |y u| ≤ 1 := by rw [abs_le,e]; omega
      exact_mod_cast this
    | succ i => simpa using k i

def height (m : ℕ) (v r n : ℝ) : ℕ :=
  let k := ((m+1 : ℕ) : ℝ)
  ⌈exp (r + (k*(r+n+1+k+v+2)+1)+2)⌉₊

namespace Scene

variable {A : Finset ℝ} {d : Desk} {c : Contact}

abbrev Grid.Stream {s : Scene R d A X} {j : ℕ} (T : Grid s c j) (M : ℕ) :=
  (T.ι × Fin M) × Fin j × Fin j

abbrev Grid.collect {s : Scene R d A X} {j M : ℕ} (T : Grid s c j)
    (i : T.Stream M) : T.Paths := (i.1.1, i.2)

theorem Grid.card_stream {s : Scene R d A X} {j M : ℕ} (T : Grid s c j) :
    Fintype.card (T.Stream M) = j^(A.card+3) * M := by
  simp only [Stream,Fintype.card_prod,Fintype.card_fin,T.card]
  rw [show A.card+3 = A.card+1+2 by omega,pow_add _ (A.card+1),pow_two]
  ring

theorem quant [R.World] (s : Scene R d A X)
    (j : ℕ) (hj : 0 < j)
    {g} {x : L R U} (hx : through (s.stage g c) (cls x))
    (small : SmallLabel x 1) (n r : ℝ) (h : 0 ≤ r+n+1)
    (hr : (j : ℝ) ^ (A.card + 1) ≤ exp r) :
    let M := height A.card X.volume r n
    ∃ (T : s.Grid c j), (∀ i, T.center i ≤ g) ∧
    ∃ V, ∃ a : V ⟶ U, R.sat.loss a ≤ decay n ∧ (R.sat.k.quiet U → IsIso a) ∧
      ∃ y : T.ι × Fin M → L R V, ∑ i, y i = pull a x ∧
        (∀ i, through (T.cell i.1) (cls (y i)) ∧ SmallLabel (y i) 1) ∧
        ∀ i : T.Stream M, Good (T.band (T.collect i)) (s.H (T.node (T.collect i)) (y i.1)) := by
  intro M
  obtain ⟨T,z,e,le,hz⟩ := s.partial_grid hj hx A le_rfl
  have := X.volume_nonneg
  have card : (Fintype.card T.ι : ℝ) ≤ exp r := by rwa [T.card,Nat.cast_pow]
  have g := via_many (hx.mono (s.stage_le.trans (s.center_le _))) rfl small
    (fun i => (hz i).2) card h
  refine ⟨T,le,affordable g ?_ (fun V a ha => ?_)⟩
  · intro hu i
    rw [Bdd, ← realize.natural, RAb.res_silent _ _ hu]
    exact RAb.Part.zero _
  refine (Loc.all (fun i => (ha i).loc (exp_pos _).le)).bind (fun b hb => ?_)
  choose w hw ew using hb
  let p := pull (b ≫ a) x
  obtain ⟨i₀⟩ := T.nonempty hj
  let y := correct p w i₀
  have sum : ∑ i, (G R).res b ((G R).res a (z i)) = cls p := by
    rw [← PreAb.res_sum,← PreAb.res_sum,e,← Pre.res_comp,res_cls]
  have fit : T.Fits y := fun i => by
    rw [show cls (y i) = _ from cls_correct sum ew i₀ i]
    exact ((hz i).1.res a).res b
  have hs := small_correct (small.res (b ≫ a)) hw card (by positivity) i₀

  choose u sumu hu using fun i =>
    layers (fit i) M (fun v => (hs i v).trans (Nat.le_ceil _))
  have loc (i : T.Stream M) := s.loc_good
    (c:=T.node (T.collect i)) (g:=T.center i.1.1) (hu i.1.1 i.1.2).1
  refine (Loc.all loc).mono fun g hg => ⟨fun i => pull g (u i.1 i.2),?_,fun i =>
    ⟨(hu _ _).1.pull g,(hu _ _).2.res g⟩,hg⟩
  rw [← map_sum,Fintype.sum_prod_type]
  simp_rw [sumu]
  rw [show ∑ i, y i = p from sum_correct ..,Category.assoc,pull_comp]

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
