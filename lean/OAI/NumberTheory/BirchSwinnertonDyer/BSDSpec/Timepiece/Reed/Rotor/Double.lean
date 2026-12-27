module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Rotor.Area
public import OAI.NumberTheory.BirchSwinnertonDyer.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Record

/-! Doubling and transplanting systems. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

namespace Rotor
open _root_.CategoryTheory CategoryTheory Limits BSD BSD.SharedCat FM P3.Jump
attribute [-simp] End.one_def End.mul_def

variable {C : Type 1} [SmallCategory C] [Abelian C]
variable {X X' Y Y' : C} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}

/-- Two copies form a direct sum decomposition of target. -/
structure Pairing (f g : X ⟶ Y) : Prop where
  spans (y : El Y) : ∃ u v, ap f u + ap g v = y
  unique {u v u' v'} : ap f u + ap g v = ap f u' + ap g v' → u=u' ∧ v=v'

def twice (f g : X ⟶ Y) (S : Subobject X) := S.push f ⊔ S.push g

lemma twice_mono : Monotone (twice f g) :=
  fun _ _ h => sup_le_sup (Subobject.push_mono _ h) (Subobject.push_mono _ h)

lemma twice_push (S : Subobject X) (r : X ⟶ X') (s : Y ⟶ Y')
    (e : f ≫ s = r ≫ f') (k : g ≫ s = r ≫ g') :
    (twice f g S).push s = twice f' g' (S.push r) := by
  simp only [twice, Subobject.push_sup, ← Subobject.push_comp, e, k]

namespace Pairing
variable (h : Pairing f g)
include h

lemma test {S : Subobject X} {x x'} : ap f x + ap g x' ∈ twice f g S ↔ x ∈ S ∧ x' ∈ S := by
  simp only [twice, FM.mem_sup, FM.mem_push]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, e⟩
    obtain ⟨rfl, rfl⟩ := h.unique e
    exact ⟨hy, hz⟩
  · rintro ⟨hy, hz⟩
    exact ⟨_, ⟨_, hy, rfl⟩, _, ⟨_, hz, rfl⟩, rfl⟩

lemma finite {ι : Type*} (F : Finset ι) (S : ι → Subobject X) :
    F.inf (fun i => twice f g (S i)) = twice f g (F.inf S) := by
  refine FM.ext_iff.mpr fun {y} => ?_
  obtain ⟨u, v, rfl⟩ := h.spans y
  simp [mem_finset_inf, h.test, forall_and]

lemma size_twice [Length C] (S : Subobject X) : size (twice f g S) = 2 * size S := by
  have : Mono f := (FM.mono_iff_injective _).mpr fun _ _ e =>
    (h.unique (congrArg (· + ap g 0) e)).1
  have : Mono g := (FM.mono_iff_injective _).mpr fun _ _ e =>
    (h.unique (congrArg (ap f 0 + ·) e)).2
  have dis : S.push f ⊓ S.push g = ⊥ := by
    apply bot_unique
    simp only [FM.le_iff, FM.mem_inf, FM.mem_push, FM.mem_bot]
    rintro _ ⟨⟨u, _, rfl⟩, ⟨v, _, e⟩⟩
    have p : ap f u + ap g 0 = ap f 0 + ap g v := by simp [e]
    rw [(h.unique p).1, map_zero]
  have p := size_inf_add_size_sup (S.push f) (S.push g)
  rw [dis, size_bot, zero_add, size_push_of_mono, size_push_of_mono] at p
  rw [twice, p, two_mul]

end Pairing

/-- One cropped copy gives a pairing by moving its projection into
each of two complementary projections via trades. -/
lemma copies {a b p q x y : End Y} (h : Cross a b p x)
    (k : Cross a (1-b) q y)
    (m : X ⟶ Y) [Mono m] (e : imageSubobject m = reach a) :
    Pairing (m ≫ x.coeHom) (m ≫ y.coeHom) := by
  have ha : IsIdempotentElem a := by
    calc
      a*a = a * (p*x) := by rw [h.xy]
      _ = _ := by rw [← mul_assoc, h.ax, h.xy]
  have fixm z : a ❯ ap m z = ap m z := by
    rw [← mem_reach_idem ha, ← e]
    exact (FM.mem_imageSubobject ..).mpr ⟨_, rfl⟩
  have py : p * y = 0 := by rw [← k.by', ← mul_assoc, mul_sub, mul_one, h.xb, sub_self, zero_mul]
  have qx : q * x = 0 := by rw [← k.xb, mul_assoc, sub_mul, one_mul, h.by', sub_self, mul_zero]
  constructor
  · intro z
    obtain ⟨u, hu⟩ : ∃ u, ap m u = p ❯ z := by
      rw [← FM.mem_imageSubobject, e, mem_reach_idem ha, ← mul_act, h.ax]
    obtain ⟨v, hv⟩ : ∃ v, ap m v = q ❯ z := by
      rw [← FM.mem_imageSubobject, e, mem_reach_idem ha, ← mul_act, k.ax]
    refine ⟨u, v, ?_⟩
    rw [ap_comp, ap_comp, hu, hv]
    change x ❯ _ + y ❯ _ = _
    rw [← mul_act, ← mul_act, h.yx, k.yx, sub_act, one_act, add_sub_cancel]
  · intro u v u' v' eq
    simp only [ap_comp] at eq
    change x ❯ _ + y ❯ _ = x ❯ _ + y ❯ _ at eq
    constructor
    · apply injective_ap m
      simpa only [map_add, ← mul_act, py, h.xy, zero_act, fixm, add_zero] using congrArg (act p) eq
    · apply injective_ap m
      simpa only [map_add, ← mul_act, qx, k.xy, zero_act, fixm, zero_add] using congrArg (act q) eq

lemma Cross.map {R S : Type*} [Ring R] [Ring S] {a b x y : R}
    (h : Cross a b x y) (r : R →+* S) : Cross (r a) (r b) (r x) (r y) := by
  constructor <;> rw [← map_mul] <;> simp only [h.xy, h.yx, h.ax, h.by']

open scoped RankMetric

lemma fades_of_rank [Length C] {I : Type*} {V : I → C} {R : Subring (∀ i, End (V i))}
    {u : ℕ → R}
    (h : ∀ i, Tendsto (fun n => size (reach ((u n).val i))) atTop (𝓝 0)) :
    Fades u := by
  intro U hU
  have test (n) : ∃ x, u n * x ∈ U → ∀ y, u n * y ∈ U := by
    by_cases e : ∀ y, u n * y ∈ U
    · exact ⟨0, fun _ => e⟩
    · obtain ⟨x, hx⟩ := not_forall.mp e
      exact ⟨x, fun h => (hx h).elim⟩
  choose x hx using test
  have t : Tendsto (fun n => u n * x n) atTop (𝓝 0) := by
    refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i => ?_)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (h i)
    exact rk_comp_le_right ((x n).val i).coeHom ((u n).val i).coeHom
  exact (t.eventually (p := (· ∈ U)) hU).mono hx

lemma reach_rectangle {Z : C} {f : Y ⟶ Z} {g : X ⟶ Y} {a' : End Y} {a b : End Z}
    (hf : imageSubobject f = reach b)
    (hg : imageSubobject g = reach a')
    (e : a'.coeHom ≫ f = f ≫ a.coeHom) :
    imageSubobject (g ≫ f) = reach (a*b) := by
  change _ = imageSubobject (b.coeHom ≫ a.coeHom)
  rw [← Subobject.push_top, Subobject.push_comp, Subobject.push_top, hg, reach,
      ← Subobject.push_top, ← Subobject.push_comp, e,
      Subobject.push_comp, Subobject.push_top, hf, reach,
      ← Subobject.push_top, ← Subobject.push_comp, Subobject.push_top]

section shift
variable {K : Type} [NormedField K] {R : Type*} [Ring R] {s : Stereo K R} {u : Pitch}

private lemma band_cross (h : s.Laws u (fun c => ‖c‖ = 1)) {J : Band} (hj : J ≤ u.span)
    {x : ℝ} (hx : J.length = x) (hd : u.head x ≤ u.span) :
    Cross (s.proj false (u.head x)) (s.proj false (u.head J.snd) - s.proj false (u.head J.fst))
      (s.tay u false 1 x * s.proj false J)
      (s.repl false 1 J * s.proj false (u.head x)) := by
  have good : ‖(1 : K)‖ = 1 := by simp
  subst x
  rw [← h.tay_zero false J.snd, ← h.tay_zero false J.fst, ← h.proj_eq]
  have pf := h.proj_repl (b := false) hd (.inr good)
  have fp := h.repl_proj (b := false) hd (.inr good)
  constructor
  · rw [mul_assoc, ← mul_assoc (s.proj _ J), h.proj_repl hj (.inr good),
      ← mul_assoc, h.tay_repl hj (.inr good)]
    exact fp
  · rw [mul_assoc, ← mul_assoc (s.proj _ (u.head _))]
    rw [show s.proj _ _ * s.tay .. = s.tay .. from pf]
    rw [← mul_assoc, h.repl_tay hj (.inr good), h.repl_proj hj (.inr good)]
  · rw [← mul_assoc, Stereo.tay, pf]
  · rw [← mul_assoc, h.proj_repl hj (.inr good)]

end shift

open Common.Hodge
variable {M : Type}
variable [Length C] {p : Nat.Primes} {L : Levels}
variable {W Yw : Windows p (len : C → ℝ) L}

def Clear (E : Set M) (T : Test (Cp p) M) := ∀ μ ∈ E, T.balls μ = .unit

/-- Natural map preserving cuts away from E. -/
structure Spoke (E : Set M) (A : Stack (Cp p) M Yw) (S : Stack (Cp p) M W)
    (m : ∀ i, Yw.V i ⟶ W.V i) : Prop where
  lower {i j} (h : j ≤ i) : m i ≫ W.lower h = Yw.lower h ≫ m j
  clean (i T) (h : Clear E T) : (A.cut i T).push (m i) ≤ S.cut i T

/-- Ring in which to do the shift-and-telescope construction. -/
def drum (S : Stack (Cp p) M W) (E : Set M) : Subring (∀ i, End (W.V i)) where
  carrier := {f | (∀ {i j} (h : j ≤ i), Links (W.lower h) (f i) (f j)) ∧
                  ∀ i T, Clear E T → f i ∈ stabilizer (S.cut i T)}
  add_mem' h k := ⟨fun e => (h.1 e).add (k.1 e), fun i T t =>
    add_mem (h.2 i T t) (k.2 i T t)⟩
  neg_mem' h := ⟨fun e => by simpa only [zero_sub, Pi.neg_apply] using Links.zero.sub (h.1 e),
    fun i T t => neg_mem (h.2 i T t)⟩
  zero_mem' := ⟨fun _ => .zero, fun _ _ _ => zero_mem _⟩
  mul_mem' h k := ⟨fun e => (h.1 e).mul (k.1 e), fun i T t => mul_mem (h.2 i T t) (k.2 i T t)⟩
  one_mem' := ⟨fun _ => .one, fun _ _ _ => one_mem _⟩

variable {A : Stack (Cp p) M Yw} {S : Stack (Cp p) M W} {E : Set M}

instance [Length.Complete C] : CompleteSpace (drum S E) := by
  refine IsClosed.completeSpace_coe (s := (drum S E : Set (∀i, End (W.V i)))) (hs := ?_)
  change IsClosed {f : ∀ i, End (W.V i) |
    (∀ {i j} (h : j ≤ i), Links (W.lower h) (f i) (f j)) ∧
    ∀ i T, Clear E T → f i ∈ stabilizer (S.cut i T)}
  simp only [_root_.Set.ofPred_and, _root_.Set.ofPred_forall, links_square]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun h => ?_) (isClosed_iInter fun i => isClosed_iInter fun T =>
      isClosed_iInter fun _ => (stabilizer_closed _).preimage (continuous_apply _))
  have ev (i) : Continuous (fun f : ∀ i, End (W.V i) => (f i).coeHom) :=
    continuous_apply i
  exact isClosed_eq (by fun_prop) (by fun_prop)

lemma Spoke.turn {m} (h : Spoke E A S m) (x : drum S E) :
    Spoke E A S (fun i => m i ≫ (x.val i).coeHom) where
  lower e := by rw [Category.assoc, links_square.mp (x.property.1 e), ← Category.assoc,
      h.lower, Category.assoc]
  clean i T t := by
    rw [Subobject.push_comp]
    exact (Subobject.push_mono _ (h.clean i T t)).trans
      (sends_push.mp (x.property.2 i T t))

def openMove (S : Stack (Cp p) M W) (μ : M) (x : ℝ) : Move (Cp p) := .freq ((S.pitch μ).head x)

lemma openMove_reach {k : Keys (Cp p) M W} (h : Elementary S k) (i μ x) :
    reach (k.op i μ false (openMove S μ x)) =
      k.H i μ false (left (S.width μ) x) :=
  (h.frequency i μ false _ (by rw [h.width]; exact left_in (S.width_pos _).le _)).2.1

variable [Length.Complete C] {τ : Tuning} (r : S.Laws τ)

def rod (r : S.Laws τ) (a : E) (u : Move (Cp p)) : drum S E :=
  ⟨fun i => S.keys.op i a false u,
   fun h => links_square.mpr (r.elementary.lower h _ _ _),
   fun i T h => sends_push.mpr (by
    rw [← r.raw_single i T]
    exact r.raw_stable i a false u {T} (by simpa using h a a.property))⟩

def stub (r : S.Laws τ) (a : E) (x : ℝ) := rod r a (openMove S a x)

variable (a b : E)

lemma comm (h : a.val ≠ b.val) (u v) : Commute (rod r a u) (rod r b v) :=
  Subtype.ext (funext fun i => (r.elementary.commute i _ _ _ _ u v h).eq)

private lemma stub_fades {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Fades (fun i => stub r a (u i)) := by
  apply fades_of_rank
  intro i
  have rk (n) : size (reach ((stub r a (u n)).val i)) =
      len (W.V i) * (clip (S.width a) (u n) / S.width a) := by
    change size (reach (S.keys.op i a false (openMove S a _))) = _
    rw [openMove_reach r.elementary]
    have eq := r.elementary.size i a false (left (S.width a) (u n))
      (by rw [r.elementary.width]; exact left_in (S.width_pos _).le _)
    have l : (left (S.width a) (u n)).length = clip (S.width a) (u n) := sub_zero _
    rw [r.elementary.width, l] at eq
    exact eq
  simp_rw [rk]
  have t : Tendsto (fun n => clip (S.width a) (u n)) atTop (𝓝 (clip (S.width a) 0)) :=
    tendsto_const_nhds.max (tendsto_const_nhds.min hu)
  simpa [clip] using (t.div_const (S.width a)).const_mul (len (W.V i))

omit [Length.Complete C] in
private lemma cross_pi {A B X Y : drum S E}
    (h : ∀ i, Cross (A.val i) (B.val i) (X.val i) (Y.val i)) :
    Cross A B X Y :=
  ⟨Subtype.ext (funext fun i => (h i).xy), Subtype.ext (funext fun i => (h i).yx),
    Subtype.ext (funext fun i => (h i).ax), Subtype.ext (funext fun i => (h i).by')⟩

lemma strip (hne : a.val ≠ b.val) : Strip (S.width a) (stub r a) (stub r b) where
  fades hu := stub_fades r a hu
  comm _ _ := comm r _ _ hne _ _
  top := by
    let d := S.pitch a
    refine Subtype.ext (funext fun i => ?_)
    change (S.stereo i a).proj false (d.head d.aperture) = 1
    have e : d.head d.aperture = d.span := by
      simp [Pitch.head, Pitch.span, Pitch.clip, d.aperture_pos.le]
    rw [e]
    exact (r.stereo_laws i a).proj_span _
  nested {x y} h := by
    constructor
    · refine Subtype.ext (funext fun i => ?_)
      have e := (r.stereo_laws i a).tay_absorb' false 0 h
      rw [(r.stereo_laws i a).tay_zero, (r.stereo_laws i a).tay_zero] at e
      exact e
    · refine Subtype.ext (funext fun i => ?_)
      have e := (r.stereo_laws i a).tay_absorb false 0 h
      rw [(r.stereo_laws i a).tay_zero, (r.stereo_laws i a).tay_zero] at e
      exact e
  shift {x y} hx hy hL := by
    let d := S.pitch a
    let J : Band := ⟨(y-x, y), sub_le_self y hx⟩
    have hj : J ≤ d.span := ⟨sub_nonneg.mpr hy, hL⟩
    have len : J.length = x := sub_sub_cancel y x
    have hd : d.head x ≤ d.span := left_in d.aperture_pos.le _
    refine ⟨rod r a (.taylor (d.head x) 1) * rod r a (.freq J),
      rod r a (.taylor J 1) * stub r a x, ?_, ?_⟩
    · exact cross_pi (fun i => band_cross (r.stereo_laws i a) hj len hd)
    · intro z
      exact ⟨(comm r b a hne.symm _ _).mul_right (comm r b a hne.symm _ _),
        (comm r b a hne.symm _ _).mul_right (comm r b a hne.symm _ _)⟩

include r in
theorem rotate {μ ν : M} (hne : μ ≠ ν) (hμ : μ ∈ E) (hν : ν ∈ E)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ S.width μ) (hy' : y ≤ S.width ν)
    (eq : x*y = S.width μ/2*S.width ν) {m} (h : Spoke E A S m) (mono : ∀ i, Mono (m i))
    (im : ∀ i, imageSubobject (m i) =
      reach (S.keys.op i μ false (openMove S μ x) * S.keys.op i ν false (openMove S ν y))) :
    ∃ f g, Spoke E A S f ∧ Spoke E A S g ∧ ∀ i, Pairing (f i) (g i) := by
  let a : E := ⟨_, hμ⟩
  let b : E := ⟨_, hν⟩
  have : IsUniformAddGroup (drum S E) :=
    inferInstanceAs (IsUniformAddGroup (drum S E).toAddSubgroup)
  obtain ⟨⟨p, u, hu⟩, ⟨q, v, hv⟩⟩ :=
    (strip r a b hne).two_halves (strip r b a hne.symm) hx hy hx' hy' eq
  refine ⟨_, _, h.turn u, h.turn v, fun i => ?_⟩
  let ev := (Pi.evalRingHom (fun i => End (W.V i)) i).comp (drum S E).subtype
  have t := hv.map ev
  rw [map_sub, map_one] at t
  exact copies (hu.map ev) t _ (im i)

end Rotor
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
