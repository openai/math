module

public import OAI.Geometry.PlaneColoring.Wall.CarrierCollapse
public import OAI.Topology.DisjointGluing

/-! Wall resolutions: separating a pair of colors over each singular site. -/

open OAI.Topology OAI.GeometricTopology.Continuum

@[expose] public section
noncomputable section
open Set Filter _root_.Topology
namespace OAI.Geometry.PlaneColoring.Wall

variable {α : Type}

structure Resolution (sing : Set ℂ) (bad lit : ℂ → α → Prop)
    (guard : Set ℂ) (ε : ℝ) where
  proj : ℂ → ℂ
  continuous : Continuous proj
  close (x) : dist x (proj x) < ε
  fixed_nh ⦃x⦄ : x ∈ guard → ∀ᶠ y in 𝓝 x, proj y = y
  fixed_back ⦃x⦄ : proj x ∈ guard → proj x = x
  Keep : ℂ → α → Prop
  closed (a) : IsClosed {x | Keep x a}
  drop ⦃x a⦄ : lit (proj x) a → ¬Keep x a → proj x ∈ sing ∧ bad (proj x) a
  separate ⦃x a b⦄ : proj x ∈ sing → bad (proj x) a → bad (proj x) b →
    Keep x a → Keep x b → a = b
  unique_regular ⦃x y⦄ : proj x = proj y → proj x ∉ sing → x = y
  unique_kept ⦃x y a⦄ : proj x = proj y → proj x ∈ sing → bad (proj x) a →
    Keep x a → Keep y a → x = y

structure Chart (sing : Set ℂ) (bad lit : ℂ → α → Prop) (guard : Set ℂ) where
  hood : Set ℂ
  b : α
  d : α
  up : ℂ
  norm_up : ‖up‖ = 1
  safe ⦃x⦄ : x ∈ hood → x ∉ guard
  sing_iff ⦃x⦄ : x ∈ hood → (x ∈ sing ↔ lit x b ∧ lit x d)
  bad_iff ⦃x⦄ : x ∈ hood → x ∈ sing → ∀ a, (bad x a ↔ a = b ∨ a = d)
  separated ⦃x y⦄ : x ∈ hood → y ∈ hood → lit x b → lit y d →
    ∀ s : ℝ, y = x + s • up → x = y

structure Swatch (sing : Set ℂ) (bad lit : ℂ → α → Prop) (guard : Set ℂ) (ε : ℝ)
    extends Patch ε where
  chart : Chart sing bad lit guard
  sub : closure zone ⊆ chart.hood
  B_iff ⦃x⦄ : x ∈ zone → (x ∈ B ↔ lit x chart.b)
  D_iff ⦃x⦄ : x ∈ zone → (x ∈ D ↔ lit x chart.d)

structure Family (sing : Set ℂ) (bad lit : ℂ → α → Prop) (guard : Set ℂ) (ε : ℝ) where
  pos : 0 < ε
  Idx : Type
  p : Idx → Swatch sing bad lit guard ε
  cover ⦃x⦄ : x ∈ sing → ∃ i, x ∈ (p i).zone
  unique ⦃i j x⦄ : x ∈ (p i).zone → x ∈ (p j).zone → i = j
  locallyFinite : LocallyFinite (fun i => (p i).zone)

variable {sing guard : Set ℂ} {bad lit : ℂ → α → Prop} {ε : ℝ}

lemma Chart.swatch (C : Chart sing bad lit guard)
    (closed : ∀ a, IsClosed {x | lit x a})
    {x₀} (hx₀ : x₀ ∈ sing) (hc : x₀ ∈ C.hood) (hε : 0 < ε)
    {U : Set ℂ} (hop : IsOpen U) (hk : IsCompact (closure U)) (hs : closure U ⊆ C.hood) :
    ∃ p : Swatch sing bad lit guard ε, p.zone = U := by
  let K := insert x₀ (closure U)
  have hK : K ⊆ C.hood := insert_subset hc hs
  obtain ⟨hb, hd⟩ := (C.sing_iff hc).mp hx₀
  let p : Swatch sing bad lit guard ε := {
    pos := hε
    zone := U
    zone_open := hop
    compact := hk
    B := K ∩ {x | lit x C.b}
    D := K ∩ {x | lit x C.d}
    compact_B := (hk.insert x₀).inter_right (closed _)
    compact_D := (hk.insert x₀).inter_right (closed _)
    meets_B := ⟨x₀, mem_insert _ _, hb⟩
    meets_D := ⟨x₀, mem_insert _ _, hd⟩
    up := C.up
    norm_up := C.norm_up
    separated := fun _ _ hx hy => C.separated (hK hx.1) (hK hy.1) hx.2 hy.2
    chart := C
    sub := hs
    B_iff := fun _ hx => ⟨And.right,fun h => ⟨Or.inr (subset_closure hx),h⟩⟩
    D_iff := fun _ hx => ⟨And.right,fun h => ⟨Or.inr (subset_closure hx),h⟩⟩ }
  exact ⟨p,rfl⟩

lemma exists_family (closed : ∀ a, IsClosed {x | lit x a}) (hc : IsClosed sing)
    (hd : Dust sing) (chart : ∀ x ∈ sing, ∃ C : Chart sing bad lit guard, C.hood ∈ 𝓝 x)
    (hε : 0 < ε) :
    Nonempty (Family sing bad lit guard ε) := by
  classical
  choose C hC using chart
  let f (x) := if hx : x ∈ sing then (C x hx).hood else ∅
  obtain ⟨U,hcov,hdj,hlf,hU⟩ := hd.patch hc (f := f)
    (fun x hx => by simpa only [f,dite_eq_left hx] using hC x hx)
  have hs (i : U) : ∃ p : Swatch sing bad lit guard ε, p.zone = i.val := by
    obtain ⟨hop,hk,x,hx,hsub⟩ := hU i i.prop
    exact (C x hx).swatch closed hx (mem_of_mem_nhds (hC x hx)) hε hop hk
      (by simpa only [f,dite_eq_left hx] using hsub)
  choose p hp using hs
  refine ⟨⟨hε,U,p,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨u,hu,hxu⟩ := hcov hx
    exact ⟨⟨u,hu⟩, by rw [hp]; exact hxu⟩
  · intro i j x
    rw [hp,hp]
    intro hi hj
    apply Subtype.ext
    by_contra hne
    exact disjoint_left.mp (hdj i.prop j.prop hne) (subset_closure hi) (subset_closure hj)
  · simp only [hp]
    exact hlf

variable {x y : ℂ} {a b : α}

namespace Swatch
variable (p : Swatch sing bad lit guard ε)

def Keep (x : ℂ) (a : α) : Prop :=
  (a = p.chart.b → p.shift x = p.h x) ∧ (a = p.chart.d → p.shift x = -p.h x)

lemma closed (a) : IsClosed {x | p.Keep x a} := by
  unfold Keep
  rw [ofPred_and, ofPred_forall, ofPred_forall]
  exact (isClosed_iInter (fun _ => isClosed_eq p.shift_continuous p.h_continuous)).inter
    (isClosed_iInter (fun _ => isClosed_eq p.shift_continuous p.h_continuous.neg))

lemma keep_off (hx : x ∉ p.zone) (a) : p.Keep x a := by
  have := (p.shift_spec x).1.trans (p.h_zero hx).le
  have hs := abs_nonpos_iff.mp this
  simp [Keep,hs,p.h_zero hx]

lemma hood (hx : x ∈ p.zone) : x ∈ p.chart.hood :=
  p.sub (subset_closure hx)

lemma sing_iff (hx : x ∈ p.zone) : x ∈ sing ↔ x ∈ p.B ∩ p.D := by
  rw [mem_inter_iff,p.B_iff hx,p.D_iff hx]
  exact p.chart.sing_iff (p.hood hx)

lemma drop (hx : x ∈ p.zone) (hl : lit (p.target x) a)
    (hn : ¬p.Keep x a) : p.target x ∈ sing ∧ bad (p.target x) a := by
  have hy := p.inside hx
  suffices p.target x ∈ sing ∧ (a = p.chart.b ∨ a = p.chart.d) by
    exact ⟨this.1,(p.chart.bad_iff (p.hood hy) this.1 a).mpr this.2⟩
  rw [p.sing_iff hy]
  rcases not_and_or.mp hn with hn | hn
  · obtain ⟨rfl,hne⟩ := Classical.not_imp.mp hn
    have hb := (p.B_iff hy).mpr hl
    exact ⟨⟨hb,by_contra fun hd => hne (p.top hb hd)⟩, .inl rfl⟩
  · obtain ⟨rfl,hne⟩ := Classical.not_imp.mp hn
    have hd := (p.D_iff hy).mpr hl
    exact ⟨⟨by_contra fun hb => hne (p.bottom hd hb),hd⟩, .inr rfl⟩

lemma separate (hx : x ∈ p.zone)
    (ha : a = p.chart.b ∨ a = p.chart.d)
    (hb : b = p.chart.b ∨ b = p.chart.d)
    (hka : p.Keep x a) (hkb : p.Keep x b) : a = b := by
  have hpos := p.h_pos hx
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> try rfl
  · linarith [hka.1 rfl,hkb.2 rfl]
  · linarith [hka.2 rfl,hkb.1 rfl]

end Swatch

namespace Family
variable (F : Family sing bad lit guard ε)

def maps : ZoneMaps F.Idx ℂ where
  zone i := (F.p i).zone
  move i := (F.p i).target
  open_zone i := (F.p i).zone_open
  unique := F.unique
  locallyFinite := F.locallyFinite
  outside := fun i _ => (F.p i).outside
  continuous_move i := (F.p i).continuous

lemma inside (i) : MapsTo (F.maps.move i) (F.maps.zone i) (F.maps.zone i) :=
  fun _ => (F.p i).inside

lemma back {i} (hx : F.maps.glue x ∈ (F.p i).zone) : x ∈ (F.p i).zone :=
  (F.maps.mem_iff F.inside).mp hx

lemma onZone {i} (hx : x ∈ (F.p i).zone) :
    F.maps.glue x = (F.p i).target x :=
  F.maps.onZone hx

lemma transfer {i} (hx : F.maps.glue x ∈ (F.p i).zone)
    (e : F.maps.glue x = F.maps.glue y) :
    (F.p i).target x = (F.p i).target y := by
  rw [← F.onZone (F.back hx), ← F.onZone (F.back (e ▸ hx))]
  exact e

def resolution : Resolution sing bad lit guard ε where
  proj := F.maps.glue
  continuous := F.maps.continuous
  close x := by
    by_cases hx : ∃ i, x ∈ (F.p i).zone
    · obtain ⟨i,hx⟩ := hx
      rw [F.onZone hx]
      exact (F.p i).dist_lt x
    · rw [F.maps.off (not_exists.mp hx),dist_self]
      exact F.pos
  fixed_nh _ hx := F.maps.off_eventually fun i hi =>
    (F.p i).chart.safe ((F.p i).sub hi) hx
  fixed_back _ hx := F.maps.off_back F.inside fun i hi =>
    (F.p i).chart.safe ((F.p i).hood hi) hx
  Keep x a := ∀ i, (F.p i).Keep x a
  closed a := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i => (F.p i).closed a
  drop x a hl hn := by
    obtain ⟨i, hn⟩ := not_forall.mp hn
    have hx : x ∈ (F.p i).zone := by_contra fun hx => hn ((F.p i).keep_off hx a)
    rw [F.onZone hx] at hl ⊢
    exact (F.p i).drop hx hl hn
  separate _ _ _ hs ha hb hka hkb := by
    obtain ⟨i,hx⟩ := F.cover hs
    have h := (F.p i).chart.bad_iff ((F.p i).hood hx) hs
    exact (F.p i).separate (F.back hx) ((h _).mp ha) ((h _).mp hb) (hka i) (hkb i)
  unique_regular x y e hs := by
    by_cases hx : ∃ i, F.maps.glue x ∈ (F.p i).zone
    · obtain ⟨i,hx⟩ := hx
      apply (F.p i).unique_regular (F.transfer hx e)
      rw [← F.onZone (F.back hx), ← (F.p i).sing_iff hx]
      exact hs
    · have h := not_exists.mp hx
      have h' : ∀ i, F.maps.glue y ∉ (F.p i).zone := e ▸ h
      exact (F.maps.off_back F.inside h).symm.trans (e.trans (F.maps.off_back F.inside h'))
  unique_kept _ _ _ e hs ha hk hk' := by
    obtain ⟨i,hx⟩ := F.cover hs
    rcases ((F.p i).chart.bad_iff ((F.p i).hood hx) hs _).mp ha with hb|hd
    · exact (F.p i).unique_top (F.transfer hx e) ((hk i).1 hb) ((hk' i).1 hb)
    · exact (F.p i).unique_bottom (F.transfer hx e) ((hk i).2 hd) ((hk' i).2 hd)

end Family

theorem exists_resolution (closed : ∀ a, IsClosed {x | lit x a}) (hc : IsClosed sing)
    (hd : Dust sing) (chart : ∀ x ∈ sing, ∃ C : Chart sing bad lit guard, C.hood ∈ 𝓝 x)
    (hε : 0 < ε) :
    Nonempty (Resolution sing bad lit guard ε) :=
  (exists_family closed hc hd chart hε).map Family.resolution

end OAI.Geometry.PlaneColoring.Wall
