module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Stencil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Chroma
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Seam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.StationShard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Eventual


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ENNReal

open P4 Stars
variable {n : Node} {C : Context} {J : Finset ℝ}

structure Clear (X : Station n) (s : Finset ℝ) (x : Paint) : Prop where
  hit : ∀ {i}, i ∈ s → X.seat.Hit {i} x → X.seat.Hit s x
  turn : ∀ {i j}, i ∈ s → j ∈ s → X.seat.Hit s x →
    (Route.refl X).turn s i j x = 𝟙 _

def Plain (X : Station n) (m : Canvas J) : Prop :=
  ∀ s x, Good (m.star s) x → Clear X (m.star s).face x

lemma see_hue {B : Type*} {f : G → B} (h : n.Hue f) :
    ∃ F : Glass, Suitable n F ∧
      ∀ {x y}, F.quotient x = F.quotient y → f x = f y := by
  obtain ⟨F, hF, k⟩ := (h.relative (show 0 ∈ ({0,1} : Finset ℝ) by simp)
    (show 1 ∈ _ by simp)).seen
  refine ⟨F, hF, fun {x y} e => ?_⟩
  simpa using k (x := fun i => if i = 0 then x else 1) (y := fun i => if i = 0 then y else 1)
    1 n.dec.one_mem (fun i _ => by split <;> simp [e])

def Controls (X : Station n) (F : Glass) : Prop :=
  ∀ s x, (∀ i ∈ s, ∀ j ∈ s, F.quotient (x i) = F.quotient (x j)) → Clear X s x

lemma controls (X : Station n) :
    ∃ F : Glass, Suitable n F ∧ Controls X F := by
  classical
  let K := X.seat.K
  obtain ⟨f, c, q⟩ := X.seat.extend_q
  let e (a : G) := if a ∈ K then some (X.tick (f a)) else none
  have hue : n.Hue (· ∈ K) := hue_subgroup _ X.seat.isOpen X.seat.ker_le
  have h : n.Hue e := by
    refine ⟨(hue.lc.prodMk (X.lc_tick.comp_continuous c)).comp
      (fun w => if w.1 then some w.2 else none), fun {a b} d => ?_⟩
    by_cases ha : a ∈ K
    · have hb := (hue.eq_of d).mp ha
      rw [show e a = _ from ite_eq_left ha, show e b = _ from ite_eq_left hb,
        q a ha, q b hb]
      let s : K := ⟨_, X.seat.ker_le d⟩
      have : (⟨b,hb⟩ : K) = ⟨a,ha⟩ * s := Subtype.ext (mul_inv_cancel_left ..).symm
      rw [this, map_mul, X.seat.q_ker s d, mul_one]
    · have hb : b ∉ K := fun hb => ha ((hue.eq_of d).mpr hb)
      simp [e, ha, hb]
  obtain ⟨F, hF, eq⟩ := see_hue h
  refine ⟨F, hF, ?_⟩
  intro s x flat
  have same i hi j hj (u : G) : e (x i * u) = e (x j * u) :=
    eq (by rw [map_mul, map_mul, flat i hi j hj])
  constructor
  · intro i hi hit
    obtain ⟨u, hu, m⟩ := Seat.hit_iff.mp hit
    have k : x i * u ∈ K := m i (by simp)
    refine Seat.hit_iff.mpr ⟨u, hu, fun j hj => ?_⟩
    by_contra hbad
    change x j * u ∉ K at hbad
    simpa [e, k, hbad] using same i hi j hj u
  · intro i j hi hj hit
    obtain ⟨u, hu, m⟩ := Seat.hit_iff.mp hit
    change ∀ k ∈ _, _ ∈ K at m
    let g k := f (x k * u)
    have tags : X.seat.Tags s x g :=
      ⟨u, hu, fun k hk => ⟨m k hk, (q _ _).symm⟩⟩
    have tick : X.tick (g i) = X.tick (g j) := by
      simpa [g, e, m i hi, m j hj] using same i hi j hj u
    rw [Route.turn_tags _ hi hj tags, Route.refl_ab, Category.id_comp, ← tick]
    exact X.tock_tick _

open Classical in
def rimColor (F : Glass) (a : Spokes) : Spokes :=
  ⟨a.face, a.root, a.root_mem, fun i g => if F.quotient g = 1 then a.wind i g else 0⟩

lemma rimColor_bound (F) (a) (i) : (rimColor F a).wind i ≤ a.wind i := by
  intro g
  dsimp only [rimColor]; split
  · exact le_rfl
  · exact Window.zero_le _

lemma le_rimColor (F) (a) : a ≤ rimColor F a :=
  Aster.le_root le_rfl rfl (fun i _ => rimColor_bound _ _ i)

lemma rimColor_glass {F} {a} {x} (h : Good (rimColor F a) x) :
    ∀ i ∈ a.face, ∀ j ∈ a.face, F.quotient (x i) = F.quotient (x j) := by
  have all i (hi : i ∈ a.face) : F.quotient (x i) = F.quotient (x a.root) := by
    rcases eq_or_ne i a.root with rfl | n
    · rfl
    suffices F.quotient (x i * (x a.root)⁻¹) = 1 by
      simpa only [map_mul, map_inv, mul_inv_eq_one] using this
    by_contra bad
    exact h i ⟨hi, n⟩ (ite_eq_right bad)
  exact fun i hi j hj => (all i hi).trans (all j hj).symm

lemma rimColor_mono (F) : Monotone (rimColor F) := by
  intro a b h
  refine ⟨h.1, fun x hx => ?_⟩
  have ha := (h.trans (le_rimColor F b)).2 hx
  refine ⟨ha.1, fun i hi => ?_⟩
  have e := rimColor_glass (Good.of_mask hx) i (h.1 hi.1) a.root (h.1 a.root_mem)
  simpa [rimColor, e] using ha.2 i hi

section

variable (S : Stencil) (F : Glass) (ne : J.Nonempty)

def base : Stars.Mesh J G :=
  S.mesh G le_rfl (fun s => ⟨_, s.property.2.choose_spec⟩)

def stampBoard (ne : J.Nonempty) : Canvas J where
  star s := rimColor F ((base S).star s)
  face s := (base S).face s
  mono := (rimColor_mono F).comp (base S).mono
  ne := ne

lemma short {ℓ} {L} (live : (J : Set ℝ) ⊆ L)
    (hF : Suitable n F) (h : S.width J.card < ℓ) (s : Faces J) :
    (n.base L).Short ℓ ((stampBoard S F ne).star s) := by
  classical
  have b : (n.base L).Short ℓ ((base S).star s) := S.mesh_short _ _ live h s
  refine ⟨⟨b.1.1, fun i => ?_⟩, fun i hi => (b.2 i hi).of_le (rimColor_bound _ _ i)⟩
  exact hF.hue.zip (b.1.2 i) (fun g w => if g = 1 then w else 0)

lemma plain {X : Station n} (h : Controls X F) : Plain X (stampBoard S F ne) :=
  fun s _ hx => h _ _ (rimColor_glass (a := (base S).star s) hx)

lemma wind_times (s : Faces J) (i) :
    (((stampBoard S F ne).star s).spoke i).times.Nonempty := by
  let canopy := (S.up (J.card - s.val.card)).canopy
  refine ⟨canopy.lo, 1, ?_⟩
  have eq : ((stampBoard S F ne).star s).spoke i 1 = canopy.window := by
    simp [stampBoard, rimColor, Aster.spoke]
    rfl
  rw [eq, canopy.core ⟨le_rfl, canopy.lt.le⟩]
  exact canopy.pos

lemma near (h : S.width J.card < Real.log 2) (s : Faces J) :
    Near ((stampBoard S F ne).star s) := by
  intro i _
  refine (neg_lt_neg h).trans_le (le_csInf (wind_times S F ne s i) ?_)
  rintro t ⟨g, pos⟩
  exact (abs_le.mp (S.window_bound _ s.val.card _
    (pos.trans_le (rimColor_bound F ((base S).star s) i g t)))).1

end

open Filter
variable {S : Finset Nat.Primes} (D : Sheet C)

def scale (z : ℝ) (a : Wheel C (.glob S)) : Wheel C (.glob S) :=
  ⟨a.val.scale (fun _ => z), Base.Short.scale a.property _⟩

lemma good_scale {z} {a : Wheel C (.glob S)} {x}
    (h : Good (scale z a).val x) : Good a.val x := by
  obtain ⟨y, hy, rfl⟩ := h.mask
  have := Good.of_mask ((a.val.mem_scale_mask _ y).mp hy)
  exact this

lemma zoom (z) (a : Wheel C (.glob S)) (i) :
    Spoke.Zoom (Real.exp z) (a.val.spoke i) ((scale z a).val.spoke i) := by
  refine ⟨Real.exp_pos _, fun g t => ?_⟩
  simp [scale, Aster.spoke]

lemma ratio_scale (z) (a : Wheel C (.glob S)) :
    Real.exp z * ratio D (scale z a) =
      Real.exp z ^ a.val.face.card * ratio D a := by
  have e : harvest (scale z a).val =
      (Real.exp z) ^ (leaves a.val).card * harvest a.val := by
    unfold harvest
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => (zoom z a i).mass)
  have d : (leaves a.val).card + 1 = _ :=
    Finset.card_erase_add_one a.val.root_mem
  rw [ratio, ratio, ← d, e, ← mul_div_assoc, ← mul_assoc, ← pow_succ', mul_div_assoc]
  rfl

lemma ratio_gap [Fintype (Facet J)] (a : Wheel C (.glob S)) (fac : Facet J → Wheel C (.glob S))
    (face : a.val.face = J) (facet : ∀ s, (fac s).val.face = s.val.val)
    (pos : 0 < ratio D a) :
    ∃ z : ℝ, 0 ≤ z ∧ ∑ s, turnRate S * ratio D (scale z (fac s)) < ratio D (scale z a) := by
  obtain ⟨z, nn, hz⟩ := ((eventually_ge_atTop 0).and (Real.tendsto_exp_atTop.eventually
    (eventually_gt_atTop ((turnRate S * ∑ s, ratio D (fac s)) / ratio D a)))).exists
  refine ⟨z, nn, ?_⟩
  rw [← Finset.mul_sum, ← mul_lt_mul_iff_right₀ (Real.exp_pos z), mul_left_comm _ (turnRate S),
    Finset.mul_sum]
  have d (s : Facet J) : (fac s).val.face.card = J.card - 1 := by rw [facet]; have := s.property; omega
  simp only [ratio_scale, d, face, ← Finset.mul_sum]
  rw [mul_left_comm]
  have card := Finset.card_pos.mpr (face ▸ a.val.nonempty : J.Nonempty)
  rw [show Real.exp z ^ J.card = Real.exp z ^ (J.card - 1) * Real.exp z by
    rw [← pow_succ, Nat.sub_add_cancel card], mul_assoc]
  exact mul_lt_mul_of_pos_left ((div_lt_iff₀ pos).mp hz) (by positivity)

def spread (m : Canvas J) (z : ℝ) : Canvas J where
  star s := (m.star s).scale (fun _ => z)
  face := m.face
  mono := fun _ _ h => Aster.scale_mono _ (m.mono h)
  ne := m.ne

attribute [local instance] facetFintype

theorem scheme (X : Station n) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty)
    (v : SPlace ℚ S) (hv : v ≠ SPlace.arch S)
    (F : Glass) (hf : Controls X F) (hn : Suitable n F) (hg : Suitable (.glob S) F) :
    ∃ (m : Canvas J) (w : Fits m (.glob S) C.model.axes),
      Windfall D w v ∧ Fits m n C.model.axes ∧ Plain X m := by
  obtain ⟨T, hT, _⟩ := Stencil.exists_small J.card (Real.log_pos (by norm_num : (1:ℝ)<2)) 0
  let m := stampBoard T F ne
  have w : Fits m (.glob S) C.model.axes :=
    fun s => Node.ok_short _ (short T F ne live hg hT s)
  let a : Wheel C (.glob S) := w.sun
  have pos : 0 < ratio D a := by
    refine div_pos (Finset.prod_pos fun i hi => ?_) (D.area_pos _)
    have leaf : a.val.Leaf i := let h := Finset.mem_erase.mp hi; ⟨h.2, h.1⟩
    exact (a.valid.arithmetic i leaf).mass_pos_iff.mpr (Spoke.times_nonempty.mp (wind_times T F ne _ _))
  obtain ⟨z, _hz, gap⟩ := ratio_gap D a w.moon w.full (fun _ => m.face _) pos
  refine ⟨spread m z, fun s => Base.Short.scale (w s) _, ⟨hv, ?_, gap⟩, ?_, ?_⟩
  · intro i hi
    change _ < ((scale z a).val.spoke i).lo
    rw [(zoom z a i).lo]
    exact near T F ne hT _ i hi
  · intro s
    exact Node.ok_short _ (Base.Short.scale (short T F ne live hn hT s) _)
  · intro s x h
    exact plain T F ne hf s x (good_scale (a := w.site s) (z := z) h)

theorem scheme_global (X : Station (.glob S))
    (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty) (hs : S.Nonempty) :
    ∃ (m : Canvas J) (w : Fits m (.glob S) C.model.axes) (v : SPlace ℚ S),
      Windfall D w v ∧ Plain X m := by
  obtain ⟨F, hF, cx⟩ := controls X
  obtain ⟨p, hp⟩ := hs
  obtain ⟨m, w, gap, -, plain⟩ := scheme D X live ne
    (SPlace.rat p hp) (by intro e; cases e) F cx hF hF
  exact ⟨m, w, _, gap, plain⟩

theorem scheme_local (X : Station n)
    (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty) (p : Nat.Primes) :
    ∃ (T : Finset Nat.Primes) (hp : p ∈ T) (m : Canvas J)
      (w : Fits m (.glob T) C.model.axes),
      Windfall D w (SPlace.rat p hp) ∧ Fits m n C.model.axes ∧ Plain X m := by
  obtain ⟨F, hF, cx⟩ := controls X
  obtain ⟨T, k, hp⟩ := ((GalS.eventually_ker_le F).and (eventually_finset_mem_atTop p)).exists
  refine ⟨T, hp, scheme D X live ne (SPlace.rat p hp) (by intro e; cases e) F cx hF ?_⟩
  rw [GalRam.proj_ker] at k
  exact k

theorem scheme_laur (r : Place ℚ) (X : Station (.laur r))
    (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty) :
    ∃ (T : Finset Nat.Primes) (m : Canvas J) (w : Fits m (.glob T) C.model.axes)
      (v : SPlace ℚ T), Windfall D w v ∧ r ∈ Splaces ℚ T ∧ Plain X m := by
  obtain ⟨p, e⟩ : ∃ p, ∀ T, p ∈ T → r ∈ Splaces ℚ T := by
    cases r with
    | finite z => exact ⟨z.p, fun _ h => h⟩
    | infinite _ => exact ⟨⟨2,Nat.prime_two⟩, fun _ _ => by simp⟩
  obtain ⟨T,hp,m,w,gap,-,plain⟩ := scheme_local D X live ne p
  exact ⟨T,m,w,_,gap,e _ hp,plain⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp
