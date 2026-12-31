module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
public import OAI.NumberTheory.Langlands.ShortPull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ShortExactA.Three
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

/-!
# Good coherent families: closure and pullbacks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {A B : ∀ i, (R i).Bundle} {X Y Z : ∀ i, (R i).C}
  {f : ∀ i, Mor (A i).obj (B i).obj} {g : ∀ i, Mor (B i).obj (Y i)}

/-- We can pull back a short exact sequence (f,g) along v with a
new middle term that is UI. -/
def UIPull (U : UFrame I) (f : ∀ i, Mor (A i).obj (B i).obj) (g : ∀ i, Mor (B i).obj (Y i))
    (v : ∀ i, Mor (X i) (Y i)) : Prop :=
  ∃ (C : ∀ i, (R i).Bundle) (t : ∀ i, Mor (A i).obj (C i).obj)
    (q : ∀ i, Mor (C i).obj (X i)) (m : ∀ i, Mor (C i).obj (B i).obj),
    UI U C ∧ ∀ᶠ i in U.f, ShortPull (f i) (g i) (v i) (t i) (q i) (m i)


namespace UIPull

variable {v : ∀ i, Mor (X i) (Y i)}

private theorem exists_bundle_pull
    (h : ∀ᶠ i in U.f, ShortExactA (f i) (g i))
    (hv : ∀ᶠ i in U.f, IsBundle (X i) ∨ (v i).Monic) :
    ∃ (C : ∀ i, (R i).Bundle) (t : ∀ i, Mor (A i).obj (C i).obj)
      (q : ∀ i, Mor (C i).obj (X i)) (m : ∀ i, Mor (C i).obj (B i).obj),
      ∀ᶠ i in U.f, ShortPull (f i) (g i) (v i) (t i) (q i) (m i) := by
  have h' : ∀ᶠ i in U.f, ∃ (C : (R i).Bundle) (t : Mor (A i).obj C.obj)
      (q : Mor C.obj (X i)) (m : Mor C.obj (B i).obj),
      ShortPull (f i) (g i) (v i) t q m := by
    filter_upwards [h,hv] with i h hv
    obtain ⟨W,t,q,m,hp⟩ := h.exists_pull (v i)
    have : IsBundle W := by
      rcases hv with h | h
      · exact IsBundle.of_exact hp.top
      · exact IsBundle.of_monic (hp.monic h)
    exact ⟨.of W,t,q,m,hp⟩
  simpa only [U.eventually_exists] using h'

theorem good (hp : UIPull U f g v) (ha : UI U A) : Good U X :=
  let ⟨_,_,_,_,hc,h⟩ := hp
  ⟨_,_,ha,hc,h.mono fun _ hi => ⟨_,_,hi.top⟩⟩


variable [∀ i, Coherent (R i)]

theorem of_ui {C : ∀ i, (R i).Bundle} (v : ∀ i, Mor (C i).obj (Y i))
    (h : ∀ᶠ i in U.f, ShortExactA (f i) (g i))
    (ha : UI U A) (hc : UI U C) : UIPull U f g v := by
  obtain ⟨D,t,q,m,hp⟩ := exists_bundle_pull (v := v) h (.of_forall fun _ => .inl inferInstance)
  exact ⟨_, _, _, _, ha.extension hc (hp.mono fun _ hi => ⟨_,_,hi.top⟩), hp⟩

theorem of_mono (h : ∀ᶠ i in U.f, ShortExactA (f i) (g i))
    (ha : UI U A) (hb : UI U B)
    (hv : ∀ᶠ i in U.f, (v i).Monic)
    (hx : Good U X) : UIPull U f g v := by
  obtain ⟨C,t,q,m,hp⟩ := exists_bundle_pull (v := v) h (hv.mono fun _ => Or.inr)
  obtain ⟨_, D, -, hd, h⟩ := hx
  simp only [U.eventually_exists] at h
  obtain ⟨_, u, h⟩ := h
  obtain ⟨_,_,_,_,he,he'⟩ := of_ui u (hp.mono fun _ hi => hi.top) ha hd
  refine ⟨_, _, _, _, he.sandwich hb ?_, hp⟩
  filter_upwards [hp,hv,h,he'] with i hp hv h he'
  exact ⟨_, _, (R i).exact.map_epic (he'.epic h.epic), hp.monic hv⟩

theorem of_tor (h : ∀ᶠ i in U.f, ShortExactA (f i) (g i))
    (ha : UI U A) (hb : UI U B)
    (hv : ∀ᶠ i in U.f, (v i).Monic) (hx : ∀ᶠ i in U.f, IsTorsion (X i)) :
    UIPull U f g v := by
  obtain ⟨C,t,q,m,hp⟩ := exists_bundle_pull (v := v) h (hv.mono fun _ => Or.inr)
  refine ⟨_, _, _, _, ha.sandwich hb ?_, hp⟩
  filter_upwards [hp,hv,hx] with i hp hv hx
  exact ⟨_, _, ((R i).exact hp.top).exact.epic_iff.mpr (hx.zero.eq_to _), hp.monic hv⟩

end UIPull

theorem goodStable (U : UFrame I) (R : I → Arith) [∀ i, Coherent (R i)] :
    GoodStable U R where
  coker hx hy h := by
    obtain ⟨A,B,ha,hb,h'⟩ := hy
    simp only [U.eventually_exists] at h h'
    obtain ⟨v,_,h⟩ := h
    obtain ⟨_,_,h'⟩ := h'
    obtain ⟨_,_,_,_,hc,hp⟩ := UIPull.of_mono h' ha hb (h.mono fun _ hi => hi.monic) hx
    exact ⟨_,_,hc,hb,(hp.and h).mono fun _ hi => ⟨_,_,hi.1.short hi.2⟩⟩
  tor_sub hy h := by
    obtain ⟨_,_,ha,hb,h'⟩ := hy
    simp only [U.eventually_exists] at h'
    obtain ⟨_,_,h'⟩ := h'
    obtain ⟨_,hv⟩ := U.eventually_exists.mp (h.mono fun _ hi => hi.2)
    exact (UIPull.of_tor h' ha hb hv (h.mono fun _ hi => hi.1)).good ha


section

variable {S : Arith} {L M N : S.C} {u : Mor L M} {v : Mor M N}

/-- Short exact off torsion; right exact on the nose. -/
structure WeakShort (u : Mor L M) (v : Mor M N) : Prop where
  gen : (S.η.map u).Monic
  exact : ExactA u v
  epic : v.Epic

namespace WeakShort

theorem ker (h : WeakShort u v) : IsTorsion u.ker.obj := by
  have hm := S.exact.map_monic u.ker.incl_monic
  have he := S.exact.map_exact u.exact_ker
  have hz := he.monic_iff.mp h.gen
  rw [hz] at hm
  exact ⟨hm.cancel.mp (by simp)⟩

theorem range (h : WeakShort u v) : ShortExactA u.range.incl v :=
  ⟨u.range.incl_monic, ExactA.iff_range.mpr (by rw [Sb.range_incl, h.exact.range]), h.epic⟩

theorem tensor (W : S.C) (h : ShortExactA u v) : WeakShort ((tLeft W).map u) ((tLeft W).map v) := by
  obtain ⟨he,hv⟩ := S.rightExact_left W h.exact h.epic
  refine ⟨?_,he,hv⟩
  let a := S.ηT.mul W L
  let b := S.ηT.mul W M
  have hq : (tLeft (S.η W)).map (S.η.map u) ≫ₐ b.hom = a.hom ≫ₐ S.η.map ((tLeft W).map u) := by
    have k := S.ηT.monoidal.mul_nat (aid W) u
    rw [AF.map_aid] at k
    exact k
  rw [← a.inv_hom_seq (S.η.map ((tLeft W).map u)), ← hq]
  exact a.inv_monic.seq (((S.exact_leftG _).map_monic (S.exact.map_monic h.monic)).seq b.hom_monic)

end WeakShort
end

theorem Good.of_ui (k : UIClosed U R) (ha : UI U A) :
    Good U (fun i => (A i).obj) := by
  refine ⟨_, _, k.zero, ha, .of_forall fun i => ⟨0,aid _,?_⟩⟩
  let h : IsZeroA (0 : (R i).C) := .zero _
  exact
    { monic := fun _ _ _ => (h.all_eq_zero _).trans (h.all_eq_zero _).symm
      exact := fun _ => by simp [eq_comm]
      epic := fun y => ⟨y, by simp⟩ }

theorem Good.bip [∀ i, Coherent (R i)] (hx : Good U X) (hy : Good U Y) :
    Good U (fun i => bip (X i) (Y i)) := by
  obtain ⟨_,_,ha,hb,h⟩ := hx
  obtain ⟨_,_,hc,hd,k⟩ := hy
  refine ⟨_, _, ha.bip hc, hb.bip hd, ?_⟩
  filter_upwards [h,k] with i h k
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  exact ⟨_,_,h.bip k⟩

namespace Good

variable [∀ i, Coherent (R i)] {s : ∀ i, Mor (X i) (Y i)} {t : ∀ i, Mor (Y i) (Z i)}

theorem ker_range_weak (hx : Good U X)
    (h : ∀ᶠ i in U.f, WeakShort (s i) (t i)) :
    Good U (fun i => (s i).ker.obj) ∧ Good U (fun i => (s i).range.obj) := by
  have hk : Good U (fun i => (s i).ker.obj) :=
    (goodStable U R).tor_sub hx (h.mono fun i hi => ⟨hi.ker,_,(s i).ker.incl_monic⟩)
  exact ⟨hk, (goodStable U R).coker hk hx (.of_forall fun i => ⟨_,_,(s i).short_factor⟩)⟩

theorem coker_weak (hx : Good U X) (hy : Good U Y)
    (h : ∀ᶠ i in U.f, WeakShort (s i) (t i)) :
    Good U Z :=
  (goodStable U R).coker (hx.ker_range_weak h).2 hy (h.mono fun _ hi => ⟨_,_,hi.range⟩)

omit [∀ i, Coherent (R i)] in
theorem tensor_ui (k : UIClosed U R) (hx : Good U X) (ha : UI U A) :
    Good U (fun i => X i ⊗ₒ (A i).obj) := by
  obtain ⟨_,_,hs,ht,h⟩ := hx
  refine ⟨_, _, k.tensor hs ha, k.tensor ht ha, ?_⟩
  filter_upwards [h] with i h
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,(R i).exact_right (A i).obj h⟩

theorem tensor (k : UIClosed U R) (hx : Good U X) (hy : Good U Y) :
    Good U (fun i => X i ⊗ₒ Y i) := by
  obtain ⟨_,_,hs,ht,h⟩ := hy
  simp only [U.eventually_exists] at h
  obtain ⟨_,_,h⟩ := h
  exact (hx.tensor_ui k hs).coker_weak (hx.tensor_ui k ht)
    (h.mono fun i hi => WeakShort.tensor (X i) hi)

end Good

theorem UIClosed.goodClosed [∀ i, Coherent (R i)] (k : UIClosed U R) : GoodClosed U R where
  zero := Good.of_ui k k.zero
  unit := Good.of_ui k k.unit
  of_ui := Good.of_ui k
  add := Good.bip
  mul := Good.tensor k

theorem Passage.goodClosed {S : Arith} (p : Passage U R S) : GoodClosed U R := by
  have := p.coherent_src
  exact p.closed.goodClosed

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

