module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sky.Samples

/-!
# Packing a rotor bundle into a dial, reflecting all angle tests
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

namespace Stage.Rotor

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
    {σ : SpoolData K} (s : Stage σ S) {P : WireSys K} {t d A : ℝ}

section

@[instance_reducible]
def fit (X : s.I → K) {c : ℝ} (h : ∀ i, σ.mass (X i) = c) : s.D.N :=
  ⟨Ac.piObj X,c,.of_forall fun i => (h i).le⟩

theorem rank_fit (X : s.I → K) {c : ℝ} (h : ∀ i, σ.mass (X i) = c) :
    s.D.W.rank (fit s X h) = c :=
  tendsto_nhds_unique (s.tendsto_mass _) (tendsto_const_nhds.congr fun i => (h i).symm)

end

variable {s} {r : s.I → Track K} (hr : ∀ i, (r i).Grade σ A (1/t))

@[instance_reducible]
def pack : s.Rail where
  L := fit s (fun i => (r i).L) (fun i => (hr i).total)
  T b := fit s (fun i => (r i).T b) (fun i => (hr i).size b)
  read b := s.U.spoolMor _ _ _ fun i => (r i).read b

theorem good_pack : (pack hr).Intervals t A where
  size {b} hb := by
    simp only [pack]
    rw [rank_fit,max_eq_right hb.1,← mul_div_assoc,mul_one]
  total := by
    simp only [pack]
    rw [rank_fit, ← mul_div_assoc,mul_one]
  grade {a b} ha hab hb := by
    choose p hp h using fun i => (hr i).parts ha hab hb
    choose V q hV h using h
    choose i j hij using h
    refine ⟨s.U.spoolMor _ _ _ p,s.ext_wire hp,fit s V hV,s.U.spoolMor _ _ _ q,
      ?_,s.U.spoolMor _ _ _ i,s.U.spoolMor _ _ _ j,s.ext_wire hij⟩
    rw [rank_fit, ← mul_div_assoc,mul_one]

variable [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
  {O : Orchestra σ G H} {p : s.Score O.motif}
  {k : Sky s G H} {ζ : Tie G H}

section Pockets

variable {hr} (e : ∀ i, Pocket P ((r i).on s) t) (E : Pocket P (pack hr) t)

variable (k) in
structure Packed : Prop where
  place {b} (hb : b ∈ Set.Icc 0 A) :
    k.Paints (E.place b) (fun i => (e i).place b)
  film {b} (hb : b ∈ Set.Icc 0 A) {X} (z : P.pred X) :
    k.Samples (E.film b z) (fun i => (e i).film b z)

theorem exists_packed (hr : ∀ i, (r i).Grade σ A (1/t))
    (hk : p.Covered ζ k) (he : ∀ i, Clip p A (e i)) :
    ∃ E : Pocket P (pack hr) t, Packed k e E := by
  let L := (pack hr).L
  have place (b) : ∃ f : s.D.W.Mat ((pack hr).T b) L, b ∈ Set.Icc 0 A →
      k.Paints f (fun i => (e i).place b) := by
    by_cases hb : b ∈ Set.Icc 0 A
    · choose u hu using fun i => (he i).place hb
      exact ⟨p.play _ _ u, fun _ => Sky.Paints.congr (hk.repeat_mat ((pack hr).T b) L u) hu⟩
    · exact ⟨0,fun h => (hb h).elim⟩
  have film (b X) (z : P.pred X) : ∃ a : Sb (s.slip t L X), b ∈ Set.Icc 0 A →
      k.Samples a (fun i => (e i).film b z) := by
    by_cases hb : b ∈ Set.Icc 0 A
    · choose u hu using fun i => (he i).film hb z
      let Y := s.rightWire L X
      exact ⟨_,fun _ => (Sky.Paints.range (k := k) (hk.repeat_mat Y Y u) t).congr hu⟩
    · exact ⟨⊥,fun h => (hb h).elim⟩
  choose f hf using place
  choose a ha using film
  exact ⟨⟨f,fun b => a b _⟩, fun hb => hf _ hb, fun hb _ z => ha _ _ z hb⟩

variable {e} {E}

theorem packed_proj (h : Packed k e E) {b} (hb : b ∈ Set.Icc 0 A) {X} (z : P.pred X) :
    k.Samples (E.projected b z) (fun i => (e i).projected b z) :=
  (h.film hb z).push (s.root X ◁ₐ (pack hr).read b)

theorem packed_flag (h : Packed k e E) {a} (ha : a ∈ Set.Icc 0 A) (b) (X) :
    k.Samples (E.flag b a X) (fun i => (e i).flag b a X) :=
  (h.film ha ⊤).push (s.root X ◁ₐ (pack hr).read b)

theorem packed_fits (h : Packed k e E) (he : ∀ i, (e i).Fits A) :
    E.Fits A where
  endpt hb X := (((h.place hb).wl (s.root X)).range t).eq (h.film hb ⊤)
    (fun i => (he i).endpt hb X)
  read hb := ((h.place hb).seq (.wire k _)).eq (.aid k _) (fun i => (he i).read hb)
  within hb _ z := (h.film hb z).le (h.film hb ⊤)
    (.of_forall fun i => (he i).within hb z)
  mono ha hab hb _ z := (h.film ⟨ha,hab.trans hb⟩ z).le (h.film ⟨ha.trans hab,hb⟩ z)
    (.of_forall fun i => (he i).mono ha hab hb z)
  place_empty hb := (h.place hb).quiet fun i => (he i).place_empty hb

theorem packed_trial (h : Packed k e E)
    {a b} (ha : a ∈ Set.Icc 0 A) (hb : b ∈ Set.Icc 0 A)
    {X} (j : PPTrial P.pred Unit X) :
    k.Samples
      (j.read (S := (s.reel t ((pack hr).T b)).pp.toRawPP)
        (E.projected b) (fun _ => E.flag b a _))
      (fun i => j.read (S := (s.reel t (s.root ((r i).T b))).pp.toRawPP)
        ((e i).projected b) (fun _ => (e i).flag b a _)) := by
  induction j with
  | var x =>
    rcases x with z|_
    · exact packed_proj h hb z
    · exact packed_flag h ha b _
  | top => exact Sky.Samples.top _ _ _
  | bot => exact Sky.Samples.bot _ _ _
  | sup _ _ h₁ h₂ => exact h₁.sup h₂
  | inf _ _ h₁ h₂ => exact h₁.inf h₂
  | map u _ hj => exact hj.push (s.root.map u ▷ₐ (pack hr).T b)
  | pre u _ hj => exact hj.pull (s.root.map u ▷ₐ (pack hr).T b)

end Pockets

variable {B : ChartBook S} {M : PackOn B K} {g : Console M P G}
    {R : s.I → s.Rotor P t}

public theorem Bundle.dial (ht : 0 < t) (hd : 0 < d)
    (hk : p.Covered ζ k) (h : Bundle p k g ζ d (fun _ => 1/t) R) :
    ∃ D : s.Dial P t, D.Works k g d ζ := by
  let r i := (R i).r
  have hr : ∀ i, (r i).Grade σ (t+2*d) (1/t) := fun i => (h.works i).rail
  obtain ⟨x,hx⟩ := exists_packed (fun i => (R i).x) hr hk (fun i => (h.works i).clipX)
  obtain ⟨y,hy⟩ := exists_packed (fun i => (R i).y) hr hk (fun i => (h.works i).clipY)
  have tmem : t ∈ Set.Icc 0 (t+2*d) := ⟨ht.le,by linarith⟩
  have sc : t * (1/t) = 1 := by field_simp
  have bsample {X} (z : P.pred X) : k.Samples (bare k g t z) (fun _ => bare k g t z) :=
    hk.laws.expand_cut t (g.amp.base z)
  have paint (X Y : s.D.N) (f : s.Row H.F X Y) :
      k.Paints (k.floor.hmat X Y f) (fun i => k.floor.fixed (f i)) :=
    hk.laws.respects X Y f
  refine ⟨⟨pack hr,x,y⟩,good_pack hr,packed_fits hx (fun i => (h.works i).x),
    packed_fits hy (fun i => (h.works i).y),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b hb hb' ha X j
    apply tendsto_nhds_unique
      (packed_trial hx ⟨ha.1, ha.2.trans hb'⟩ ⟨hb.le,hb'⟩ j).tendsto
    have hh := h.runs hb hb' ha j
    simp only [sc,div_one] at hh
    exact hh
  · intro _ Z X z
    exact ((packed_proj hx tmem (P.ten.lcyl Z z)).push
        (tAssoc (s.root Z) (s.root X) ((pack hr).T t)).hom).eq
      ((packed_proj hx tmem z).lcyl ht (s.root Z)) (fun i => (h.works i).cyl ht Z z)
  · intro X z q hz
    exact (packed_proj hx tmem z).eq ((bsample z).cyl _) (fun i => (h.works i).clear z q hz)
  · intro b hb
    choose f hf using fun i => (h.works i).fixed hb
    exact ⟨f,(paint ((pack hr).T b) (pack hr).L f).eq (hx.place hb) hf⟩
  · intro X z
    choose f hf using fun i => (h.works i).columns z
    let Y := s.rightWire ((pack hr).T t) X
    exact ⟨_,⟨f,rfl⟩,((paint Y Y f).range t).eq (packed_proj hx tmem z) hf⟩
  · intro X z
    exact (packed_proj hx tmem z).quiet fun i => (h.works i).quiet z
  · intro b hb X z
    exact tendsto_nhds_unique ((hy.film hb z).tendsto.congr fun i => (h.works i).volume hb z)
      (hx.film hb z).tendsto
  · intro b hb X Y z u
    let v := s.root.map u ▷ₐ (pack hr).L
    exact le_of_tendsto_of_tendsto' ((hx.film hb z).push v).tendsto
      ((hy.film hb z).push v).tendsto (fun i => (h.works i).image hb z u)
  · intro X z ε hε
    obtain ⟨δ,hδ,hthin⟩ := h.thin z hε
    refine ⟨δ,hδ,?_⟩
    intro a b ha hab hb hm
    have fa := hy.film ⟨ha,hab.trans hb⟩ (⊤ : P.pred X)
    have fb := hy.film ⟨ha.trans hab,hb⟩ z
    apply le_of_tendsto (fb.tendsto.sub (fb.inf (((bsample z).cyl _).sup fa)).tendsto)
    have hh := hthin ha hab hb hm
    simp only [sc,div_one] at hh
    exact hh
  · intro X z
    have dmem : d ∈ Set.Icc 0 (t+2*d) := ⟨hd.le, by linarith⟩
    exact (hx.film dmem z).le (hy.film ⟨hd.le.trans dmem.2,le_rfl⟩ z) (h.crossing z)

end Stage.Rotor

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
