module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Desk.Run.Compress
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Desk

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat SharedCat.FM Filter Topology

attribute [local instance 2000] Preorder.smallCategory

section

variable {C : Type*} [Category* C] [Abelian C] [LengthInf C] {X : C}

/-- Rank comparison for matching (`K` is the kernel of restriction). -/
private lemma rank_match (Iall O K : Subobject X) (mono : O ⊓ K = ⊥)
    (f : X ⟶ X) (fix : O ≤ kernelSubobject (f - 𝟙 X)) (kill : K ≤ kernelSubobject f)
    (I Out : Subobject X) (le : I ≤ Iall) (h : O ⊓ (I ⊔ K) ≤ Out) :
    esize O + edefect (I.push f) Out ≤ edefect (Iall ⊔ O) K := by
  -- On the pullback, multiplication gives the match.
  have pb : I ⊓ (K ⊔ O) ≤ Out.pull f := by
    rw [FM.le_iff]
    intro x hx
    rw [mem_pull]
    obtain ⟨hx,hm⟩ := (FM.mem_inf ..).mp hx
    obtain ⟨k,hk,y,hy,e⟩ := (FM.mem_sup ..).mp hm
    have he := (mem_kernelSubobject ..).mp (FM.mem_of_le fix hy)
    rw [ap_sub, ap_id, sub_eq_zero] at he
    rw [← e, map_add, (mem_kernelSubobject ..).mp (FM.mem_of_le kill hk), zero_add, he]
    apply FM.mem_of_le h
    rw [FM.mem_inf, FM.mem_sup]
    exact ⟨hy,x,hx,-k,Subobject.neg_mem _ hk,by simp [← e]⟩

  have sizeO : edefect O K = esize O := by
    rw [← edefect_inf_of_le K (le_refl O), mono, edefect_bot]
  rw [edefect_sup, sizeO, edefect_push]
  refine add_le_add le_rfl (le_trans ?_ (edefect_mono_left le _))
  rw [← edefect_inf_of_le (K ⊔ O) (le_refl I)]
  exact edefect_mono le_rfl pb

omit [LengthInf C] in
private lemma reflects {Y : C} (f : X ⟶ Y) (O : Subobject X)
    (mono : O ⊓ kernelSubobject f = ⊥) {S T : Subobject X} (hs : S ≤ O) (ht : T ≤ O)
    (h : S.push f ≤ T.push f) : S ≤ T := by
  have hc : S ≤ ((T.push f).pull f) ⊓ O :=
    le_inf (Subobject.push_le_iff_le_pull .. |>.mp h) hs
  rwa [Subobject.pull_push, sup_comm, sup_inf_assoc_of_le _ ht, inf_comm, mono, sup_bot_eq] at hc

end

namespace Run

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C]

variable {ι : Type} [Fintype ι]
  {P : ι → Pencil} {T : Panel P C} {m : Pole} {a : ℚ}

variable {D : Desk T m a} {η : ℝ} (r : D.Run η)

/-- Composite restriction injects on output. -/
private lemma mono (Z) : r.target Z ⊓ r.K = ⊥ := by
  apply le_bot_iff.mp
  refine reflects r.gate _ (r.inject Z) inf_le_left bot_le ?_
  rw [Subobject.push_bot]
  refine le_trans (le_inf (Subobject.push_mono r.gate inf_le_left)
    ((Subobject.push_mono _ inf_le_right).trans (Subobject.push_pull_le _ _))) ?_
  rw [push_target, ← Subobject.fmap_inf, r.disjoint, Subobject.fmap_bot]

variable {X Y : Rectangle ι} {i : ι}
variable (x : X ≤ rect m a) (y : Y ≤ rect m a) (z : X+Y ≤ rect m a)
  (p : (P i).Point) (h k u : ℚ)
  (hu : (u:ℝ) < h + k - η)

include hu

private lemma matched :
    r.target (D.whole z) ⊓ (r.source (D.level x p h) (D.level y p k) ⊔ r.K) ≤
      r.target (D.level z p u) := by
  refine reflects r.gate _ (r.inject _) inf_le_left (r.target_mono (D.level_le ..)) ?_
  rw [push_target]
  refine le_trans ?_ (Subobject.fmap_mono _ (r.depth x y z p h k hu))
  rw [Subobject.fmap_inf, ← push_target, Subobject.fmap_sup, ← push_source]
  refine le_inf (Subobject.push_mono _ inf_le_left)
    ((Subobject.push_mono _ inf_le_right).trans ?_)
  rw [Subobject.push_sup]
  exact sup_le_sup le_rfl (Subobject.push_pull_le ..)

variable (hx : X.Positive) (hy : Y.Positive)

include hx hy

private lemma bound :
    esize (r.target (D.whole z)) +
      edefect ((r.source (D.level x p h) (D.level y p k)).push r.M) (r.target (D.level z p u)) ≤
        ENNReal.ofReal (r.norm * rankBound (fun j => (X+Y).2 j) (X+Y).1.width η) := by
  refine le_trans (rank_match _ _ _ (r.mono _) _ (r.fixes _) r.kills _ _
    (r.source_mono (D.level_le ..) (D.level_le ..)) (r.matched x y z p h k u hu)) ?_
  rw [K, ← edefect_push, Subobject.push_sup, push_source, push_target, ← Subobject.fmap_sup,
    Ultra.edefect_fmap_incl]
  exact ENNReal.ofReal_le_ofReal (r.joint_bound x y z hx hy r.norm_bound)

/-- Multiplication error at given tolerance η, with depth slack more than η. -/
lemma eventual_err {ε : ℝ} (hε : 0 < ε)
    (he : rankBound (fun j => (X+Y).2 j) (X+Y).1.width η < (X+Y).vol + ε) :
    ∀ᶠ n in Join.filter,
      (r.sample n).err (D.level x p h) (D.level y p k) (D.level z p u) < ε := by
  have strict :
      edefect ((r.source (D.level x p h) (D.level y p k)).push r.M) (r.target (D.level z p u)) <
        ENNReal.ofReal (r.norm * ε) := by
    have hc := (r.bound x y z p h k u hu hx hy).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff
        (mul_pos r.norm_pos (add_pos_of_nonneg_of_pos (X+Y).vol_nonneg hε))).mpr
        (mul_lt_mul_of_pos_left he r.norm_pos))
    rw [size_target, D.size_whole, mul_add,
      ENNReal.ofReal_add (mul_nonneg r.norm_pos.le (X+Y).vol_nonneg)
        (mul_nonneg r.norm_pos.le hε.le)] at hc
    exact lt_of_add_lt_add_left hc
  filter_upwards [(r.tendsto_defect ..).eventually_lt
    (ENNReal.tendsto_ofReal (r.tendsto_norm.mul_const ε)) strict] with n hn
  exact (mul_lt_mul_iff_right₀ (mul_pos (r.J.weight_pos n) (r.sample n).pos)).mp
    (lt_of_not_ge (fun h => hn.not_ge (ENNReal.ofReal_le_ofReal h)))

end Run


variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C]

variable {ι : Type} [Fintype ι] [Nonempty ι]
  {P : ι → Pencil} {T : Panel P C} {m : Pole} {a : ℚ}

variable [SymmetricCategory C]

omit [Nonempty ι] in
private lemma cost_limit {Z : Rectangle ι} (h : Z.Positive) :
    Tendsto (fun η => rankBound (fun i => Z.2 i) Z.1.width η) (𝓝 0) (𝓝 Z.vol) := by
  rw [Rectangle.vol, Rectangle.factor_of_nonneg (fun i => (h.2 i).le),
    posPart_eq_self.mpr h.1.le, mul_comm]
  exact rankBound_tendsto ..

variable (D : Desk T m a)

omit [SymmetricCategory C] in
section

omit [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C] [Nonempty ι] in
private lemma level_zero_of_not {X : Rectangle ι} (x : X ≤ rect m a)
    {i} (p : (P i).Point) (t) (h : ¬ X.Positive) :
    D.level x p t = ⊥ := by
  have hw : D.whole x = ⊥ := by
    rw [← size_eq_zero,D.size_whole]
    exact le_antisymm (not_lt.mp (Rectangle.vol_pos.not.mpr h)) X.vol_nonneg
  exact le_bot_iff.mp ((D.level_le ..).trans hw.le)

omit [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C] [Nonempty ι] in
private lemma level_anti {X : Rectangle ι} (x : X ≤ rect m a) {i} (p : (P i).Point) :
    Antitone (D.level x p) :=
  fun _ _ h => Subobject.push_mono _ ((T.jet X i p).antitone h)

private lemma clean_of (c : Sampling D.V)
    (ok : ∀ {X Y : Rectangle ι}, X.Positive → Y.Positive →
      ∀ (x : X ≤ rect m a) (y : Y ≤ rect m a) (z : X+Y ≤ rect m a)
        {i} (p : (P i).Point) (h k u : ℚ), (u:ℝ) < h + k →
          c.Ok (D.level x p h) (D.level y p k) (D.level z p u)) :
    T.Clean (M := rect m a) c := by
  have jet {X Y} (x : X ≤ rect m a) (y : Y ≤ rect m a) (z : X+Y ≤ rect m a)
      {i} (p : (P i).Point) (h k) :
      c.Ok (D.level x p h) (D.level y p k) (D.level z p (h+k)) := by
    by_cases hx : X.Positive
    swap
    · rw [D.level_zero_of_not _ _ _ hx]; exact .bot_left
    by_cases hy : Y.Positive
    swap
    · rw [D.level_zero_of_not _ _ _ hy]; exact .bot_right
    refine Sampling.Ok.of_lower ?_
    intro t ht
    obtain ⟨u,tu,hu⟩ := exists_rat_btwn ht
    obtain ⟨H,H₁,H₂⟩ := exists_rat_btwn (show (u:ℝ)-k < h from sub_lt_iff_lt_add.mpr hu)
    obtain ⟨K,K₁,K₂⟩ := exists_rat_btwn (show (u:ℝ)-H < k by linarith)
    exact (ok hx hy x y z p H K u (by linarith)).mono
      (D.level_anti x p H₂.le) (D.level_anti y p K₂.le) (D.level_anti z p tu.le)
  refine ⟨?_, fun x y z _ => jet x y z⟩
  intro _ _ x y z
  obtain ⟨p,-⟩ := (D.X Classical.ofNonempty).land.low.nonempty
  simpa only [add_zero,level_zero] using jet x y z p 0 0

end

omit [SymmetricCategory C] in
private lemma clean_iterated
    {E : Type*} (L : Filter E) (η : E → ℝ) (limit : Tendsto η L (𝓝 0))
    {A : Type*} (F : Filter A) (r : A → ∀ e, D.Run (η e))
    (c : Sampling D.V)
    (hc : c.filter = map (fun x => (r x.1 x.2.1).sample x.2.2)
      (F.curry (L.curry Join.filter))) :
    T.Clean (M := rect m a) c := by
  apply D.clean_of
  intro X Y hx hy x y z i p h k u hu
  rw [Sampling.ok_iff, tendsto_order]
  refine ⟨fun _ h => .of_forall (fun _ => h.trans_le (Sample.err_nonneg ..)), ?_⟩
  intro ε hε
  rw [hc, eventually_map, eventually_curry_iff]
  refine .of_forall (fun s => ?_)
  rw [eventually_curry_iff]
  filter_upwards [limit.eventually (gt_mem_nhds (sub_pos.mpr hu)),
    ((cost_limit (hx.add hy)).comp limit).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hε))]
    with e (he : η e < (h:ℝ) + k - u) hr
  exact (r s e).eventual_err x y z p h k u (by linarith) hx hy hε hr

/-- Clean multiplication on one desk. -/
lemma clean (hm : Pole.H ≤ m)
    (hs : D.wire.square.IsSharp (D.rate ^ 2)) :
    ∀ I : Type, [Fintype I] → [Nonempty I] → Nonempty (T.Sync (rect m a) I) := by
  classical
  intro I _ _
  -- One join, tolerance chosen from the sharp estimate.
  obtain ⟨J,K,h⟩ := D.runs hm hs
  let E := {δ : ℝ // ∃ r : D.Run (Duet.beta K δ), r.J = J ∧ r.s.δ = δ ∧ r.s.K = K}
  let L : Filter E := comap Subtype.val (𝓝[>] 0)
  have : L.NeBot := comap_neBot_iff_frequently.mpr
    (h.frequently.mono fun δ hδ => ⟨⟨δ,hδ⟩,rfl⟩)
  let η (e : E) := Duet.beta K e.val
  have limit : Tendsto η L (𝓝 0) := (Duet.beta_zero K).comp tendsto_comap
  let r (e : E) : D.Run (η e) := e.property.choose
  -- For each finite set of requests and each δ, redraw to ensure success.
  let A := Finset (Subobject (tensorPi (fun _ : I => D.V)))
  choose runs good using fun (S : A) (e : E) => redraw (r e) S
  let l : Filter (A × E × ℕ) := atTop.curry (L.curry Join.filter)
  have : l.NeBot := by
    apply Filter.neBot_iff.mpr
    intro hl
    obtain ⟨S,hS⟩ := (eventually_curry_iff.mp
      (show ∀ᶠ _ in l, False by simp [hl])).exists
    obtain ⟨_,he⟩ := (eventually_curry_iff.mp hS).exists
    exact he.exists.choose_spec
  obtain ⟨p,q,hp,hq⟩ := Sample.synchronize l
    (fun x i => (runs x.1 x.2.1 i).sample x.2.2)
    (fun _ => D.pos_V)
    (fun i _ ht => eventually_curry_iff.mpr (.of_forall fun S =>
      eventually_curry_iff.mpr (.of_forall fun e => (runs S e i).tendsto_small ht)))
    (by
      intro U
      apply eventually_curry_iff.mpr
      filter_upwards [eventually_ge_atTop {U}] with S hS
      exact eventually_curry_iff.mpr (.of_forall fun e =>
        (good S e).2.mono fun _ h => h U (hS (Finset.mem_singleton_self _))))
  exact ⟨⟨p,q,
    fun i => D.clean_iterated L η limit atTop (fun S e => runs S e i) _ (hp i),
    hq _ _ _⟩⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Panel.Prints.complete {u : Factorial} (h : T.Prints u)
    (arith : ∀ i, (P i).IsArith) (land : ∀ i, (P i).IsGeom)
    (sharp : ∀ b, (∀ i, 0 < b i) →
      (T.wire b).square.IsSharp (Rectangle.factor b * Rectangle.factor b)) :
    T.Diagonalized := by
  refine ⟨h.toLaws,h.total arith land,?_⟩
  rintro ⟨q,b⟩ ⟨hq,-,a,ha,hb⟩
  change b = flat a at hb
  subst b
  have hp : ∀ i : ι, 0 < flat a i := fun _ => ha
  obtain ⟨B⟩ := h.branch arith land hp
  let D : Desk T q a := ⟨B, (show 0 < Pole.H.width by simp).trans_le (Pole.width_le_width hq), ha⟩
  apply D.clean hq
  have he : Rectangle.factor (flat (ι:=ι) a) = D.rate := by
    rw [Rectangle.factor_of_nonneg (fun i => (hp i).le)]
    simp [flat,rate]
  rw [sq, ← he]
  exact sharp _ hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Desk
