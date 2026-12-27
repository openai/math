module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Firm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Across
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rename99
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarBounds

/-!
# Tight envelopes

Any fine twist can be increased to an ordinary twist by changing
only its durations at the refining prime. Such comparisons are called
tight. For green twists, each change of duration gives a lamp.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Track

open P2 Refinement SharedCat Log

open scoped Cut

variable {p : Nat.Primes} {I J : Type} {r : Pole}

/-- Same seams and same away parts. -/
structure Tight (D : Fine p I) (U : Plain I) : Prop where
  le : D ≤ zoom p U
  seams : D.seam = U.seam
  away (i) : (D.pole i).away = ((zoom p U).pole i).away

abbrev tintpole (p) := ordinary (RefinedPole p)

def inlay (p : Nat.Primes) (hr : 0 ≤ mass r) :
    Layout.Inclusion (WideNullLayout I Seam hr)
      (WideNullLayout I Seam (mass_ord_nonneg (RefinedPole p) hr)) where
  axes := .refl I
  twistMap := ordTw _
  live_image_sub D := by simp
  good h := ⟨by
      change (Twist.live _ _).Finite
      rw [live_ordTw]; exact h.1,
    by simpa only [null_ordTw,width_ordTw] using h.2⟩
  fam h := ⟨Filter.Eventually.mono h.1 (fun _ hx => hx.ordTw _),
    by simpa only [null_ordTw,width_ordTw] using h.2⟩
  mono _ _ h := map_rel (ordTw _) h
  base := ordTw_base ..
  boxplus _ _ _ := ordTw_boxplus ..
  axes_rfl := rfl
  live _ := live_ordTw ..
  le_iff := ordTw_le_ordTw ..

variable {D E : Fine p I} {U V : Plain I}

def gap (le : D ≤ zoom p U) : Cut (Fine p I) :=
  ⟨zoom p U - D,sub_nonneg.mpr le⟩

@[simp] theorem gap_val (le : D ≤ zoom p U) : (gap le).val = zoom p U - D := rfl

namespace Tight

def time (h : Tight D U) (i) := frond i (gap h.le)

theorem pure (h : Tight D U) : trunk (gap h.le) = 0 := by
  have a := h.seams
  have b := h.away
  apply Subtype.ext
  ext i : 2
  · simp [b]
  · simp [zoom,a]

theorem self (U : Plain I) : Tight (zoom p U) U := ⟨le_rfl,rfl,fun _ => rfl⟩

theorem time_val (h : Tight D U) (i) :
    (h.time i).val = ((zoom p U).pole i).here - (D.pole i).here := rfl

@[simp] theorem self_time (U : Plain I) (i) : (self (p := p) U).time i = 0 :=
  Subtype.ext (sub_self _)

theorem width (h : Tight D U) (i) :
    mass (h.time i).val + D.width i = U.width i := by
  conv_rhs => rw [← width_ordTw (RefinedPole p)]
  change _ = (zoom p U).width i
  rw [time_val,map_sub,Twist.width,Twist.width,
    RefinedPole.mass_eq,RefinedPole.mass_eq,h.seams,h.away i]
  rw [show (zoom p U).seam = U.seam from rfl]
  abel

theorem green (h : Tight D U) (g : D.Green) : U.Green where
  null := by simpa [Twist.Null,h.seams] using g.null
  nn i := by
    rw [← h.width]
    exact add_nonneg (map_nonneg _ (h.time i).property) (g.nn i)

theorem box (r) (h : Tight D U) (k : Tight E V) :
    Tight (D.boxplus (tintpole p r) E) (U.boxplus r V) := by
  constructor
  · rw [zoom,ordTw_boxplus]
    exact Twist.boxplus_le_boxplus _ h.le k.le
  · simp [h.seams,k.seams]
  · intro i; rw [zoom,ordTw_boxplus]
    simp [Twist.boxplus,h.away,k.away,tintpole]

theorem restrict (h : Tight D U) (j : J → I) :
    Tight (D.restrict j) (U.restrict j) := by
  refine ⟨Twist.restrict_mono j h.le, ?_,fun i => h.away _⟩
  apply SeamTuple.ext
  funext i k
  exact congrArg (fun s => s (j i) (j k)) h.seams

theorem inflate (r) (h : Tight D U) (j : I ↪ J) :
    Tight (D.inflate (tintpole p r) j) (U.inflate r j) := by
  constructor
  · rw [zoom,ordTw_inflate]
    exact Twist.inflate_mono _ _ h.le
  · simp only [Twist.seam_inflate,h.seams]
  · intro i; rw [zoom,ordTw_inflate]
    by_cases hi : i ∈ Set.range j
    · obtain ⟨a,rfl⟩ := hi
      rw [Twist.pole_inflate,Twist.pole_inflate]
      exact h.away a
    rw [Twist.pole_inflate_outside _ _ _ hi, Twist.pole_inflate_outside _ _ _ hi]

theorem idle (h : Tight D U) {i} (d : i ∉ D.live (tintpole p r)) (u : i ∉ U.live r) :
    h.time i = 0 := by
  apply Subtype.ext
  rw [time_val,zoom,pole_ordTw, ((Twist.notMem_live ..).mp d).1, ((Twist.notMem_live ..).mp u).1]
  exact sub_self _

theorem time_box (h : Tight D U) (k : Tight E V) (r) (i) :
    (box r h k).time i = h.time i + k.time i := by
  apply Subtype.ext
  simp [time_val,Twist.boxplus,zoom,tintpole]
  abel

variable (σ : SeatMode p)

def key (c) (h : Tight D U) (i : I) : Lamp c p I := .unary σ i (h.time i) (D.width i)

theorem ready (c) (h : Tight D U) (d : D.Green) (u : Firm r U) (i) :
    Ready r U (key σ c h i) :=
  ⟨u,u.fits,h.width i,d.nn i⟩

theorem key_inflate (c) (r) (h : Tight D U) (j : I ↪ J) (i) :
    (key σ c h i).map j = key σ c (inflate r h j) (j i) := by
  have e : (inflate r h j).time (j i) = h.time i := by
    apply Subtype.ext; simp [time_val,zoom]
  simp [key,e,Lamp.map]

/-- Cut down any upper bound to a tight one. -/
theorem below (l : D ≤ zoom p U) : ∃ V, Tight D V ∧ V ≤ U := by
  let V : Plain I := ⟨fun i => (D.pole i).away + RefinedPole.localPart p (U.pole i),D.seam⟩
  have a (i) : (D.pole i).away = ((zoom p V).pole i).away := by simp [zoom,V]
  have b (i) : ((zoom p V).pole i).here = ((zoom p U).pole i).here := by simp [zoom,V]
  refine ⟨V,⟨⟨fun i => ⟨(a i).le,(l.1 i).2.trans_eq (b i).symm⟩,le_rfl⟩,rfl,a⟩,
    (ordTw_le_ordTw (RefinedPole p) ..).mp ?_⟩
  exact ⟨fun i => ⟨(a i).symm.trans_le (l.1 i).1,(b i).le⟩,l.2⟩

def cap (r : Pole) (D : Fine p I) : Plain I :=
  ⟨fun i => r + (D.pole i - tintpole p r).ceil,D.seam⟩

theorem of_cap (r : Pole) (D : Fine p I) : Tight D (cap r D) where
  le := by
    refine ⟨fun i => ?_,le_rfl⟩
    simp only [cap,zoom,pole_ordTw,map_add]
    exact (sub_le_iff_le_add'.mp (RefinedPole.le_ceil (D.pole i - tintpole p r)))
  seams := rfl
  away i := by simp [cap,zoom,tintpole]

theorem cap_live (r : Pole) (D : Fine p I) :
    (cap r D).live r ⊆ D.live (tintpole p r) := by
  intro i; contrapose
  simp only [Twist.notMem_live]
  rintro ⟨e,h⟩
  have z : (0 : RefinedPole p).ceil = 0 := by
    apply ordinary_injective (RefinedPole p)
    rw [map_zero]; exact RefinedPole.ext (by simp) (by simp)
  exact ⟨by simp [cap,e,z],h⟩

variable {ι : Type} {b : Budget ι} {w : ι → ℝ}

theorem cap_local {D : ι → Fine p I} (h : LocalFam (tintpole p r) w D) :
    LocalFam r w (fun i => cap r (D i)) where
  bound := by
    obtain ⟨n,hn⟩ := h.bound
    exact ⟨_,fun i => (Set.encard_mono (cap_live r _)).trans (hn i)⟩
  seam := h.seam
  pole := by
    let f (_ : ι) (x : RefinedPole p) := r + (x - tintpole p r).ceil
    have z (i) : Set.range (cap r (D i)).pole = f i '' Set.range (D i).pole :=
      Set.range_comp (f i) _
    rw [funext z]
    exact h.pole.image f fun x =>
      (Controlled.const ..).add
        (RefinedPole.controlled_ceil (x.controlled.sub (Controlled.const ..)))

theorem cap_fits (hr : 0 ≤ mass r) {D : ι → Fine p I} {Ω}
    (h : (WideNullLayout I Seam (mass_ord_nonneg _ hr)).Fits b Ω D) :
    (WideNullLayout I Seam hr).Fits b Ω (fun i => cap r (D i)) := by
  refine ⟨⟨Filter.Eventually.mono h.fam.1 (fun _ => cap_local),fun i => ?_⟩,
    fun i => (cap_live r _).trans (h.span i)⟩
  have g := (of_cap r (D i)).green ((Firm.null_iff _).mp (h.good i)).green
  exact ⟨g.null,g.nn⟩

end Tight
end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
