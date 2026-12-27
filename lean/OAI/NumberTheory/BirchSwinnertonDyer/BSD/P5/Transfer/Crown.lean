module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.License
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Dance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Edging.Broderie
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Allowance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Asymptotic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tide


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer

open P4 OpenPort _root_.CategoryTheory CategoryTheory BSD.Bound Depth P3.Vol Log
variable {I : Type} {Y : Primary}

open Edging Atoll P3.Stars Rope

namespace Edging.Lace

def hem (l : Lace) (d : Port) : Window :=
  endpoint d.toHorizon + l.loop d.toHorizon

variable (l : Lace) (B : Basin) (d : Port)

lemma light : Window.Light (fun d : Port => d.T) l.hem := by
  have h : Window.Light Long.Horizon.T endpoint :=
    ⟨Long.Horizon.endpoint_control, _, Long.Horizon.endpoint_cap⟩
  exact (h.add ⟨l.control, l.bound⟩).comp Port.toHorizon

lemma bigger : endpoint d.toHorizon ≤ l.hem d :=
  fun _ => le_add_of_nonneg_right (Window.nonneg ..)

lemma same (t) (ht : t ≤ 2*d.T) :
    endpoint d.toHorizon t = l.hem d t := by
  have e : l.loop d.toHorizon t = 0 := by
    by_contra n
    linarith [(l.support _ _ n).1, d.one_le]
  simp [hem, e]

lemma short : ShortWind (20*d.T) (fun _ : Unit => l.hem d) := by
  refine ⟨-0.1, 19*d.T, by linarith [d.one_le], ?_⟩
  intro _ t g
  by_cases h : l.loop d.toHorizon t = 0
  · obtain ⟨a, b⟩ := endpoint_support d.toHorizon (x:=t) (by simpa [hem, h] using g.ne')
    exact ⟨a.le, b.le.trans (by linarith [d.one_le])⟩
  · obtain ⟨a, b⟩ := l.support _ _ h
    exact ⟨le_trans (by linarith [d.one_le]) a, b⟩

lemma loss_nonneg : 0 ≤ l.loss d.toHorizon := by
  obtain ⟨_, _, a, h, -⟩ := l.allowance d.toHorizon
  exact a.nonneg_left.trans h

variable (n : ℤ) (s : Center n)

local notation "source" => Panorama.base B d n s

lemma wind {j} (hj : (source).Leaf j) :
    (source).wind j = endpoint d.toHorizon := by
  let g := d.setting B
  change (((g.P.cell 0 n s).rename g.route).wind j) = _
  obtain ⟨k, _, rfl⟩ := (g.P.cell 0 n s).val.exists_of_rename_leaf g.route.e hj
  rw [Slice.Test.wind_rename]
  rfl

@[reducible] def abbey : (full B d).Test :=
  ⟨{ (source).val with wind := fun _ _ => l.hem d },
    ⟨(source).property.1.1, fun _ => B.stars.palette.const _⟩, fun _ _ => l.short d⟩

local notation "rim" => l.abbey B d n s

def niche : Set (ℝ → ℝ) :=
  {t | ∀ j ∈ (source).face, t j - t (source).center ≤ 2*d.T}

lemma box :
    BoxSector (source).face (source).center (niche B d n s) :=
  ⟨(source).mem, fun _ => Set.Iic (2*d.T), fun _ => by infer_instance, rfl⟩

lemma cover : (source).times ⊆ niche B d n s := by
  intro t ht j hj
  by_cases u : j = (source).center
  · rw [u, sub_self]
    linarith [d.one_le]
  have v := ht j ⟨hj, u⟩
  rw [wind B d n s ⟨hj, u⟩] at v
  exact (endpoint_support _ v.ne').2.le.trans (by linarith [d.one_le])

def aileron : Frill source rim where
  s := niche B d n s
  rect := (box ..).rect
  cover := cover ..
  clip := {
    sub := Finset.Subset.rfl
    center := rfl
    face := rfl
    sector := (box ..).isSector
    wind := fun _ hj => (wind B d n s hj).le.trans (l.bigger d)
    plateau := fun _ ht j hj => by
      rw [wind B d n s hj]
      exact l.same d _ (ht j hj.1)
  }

@[reducible] def jewel : Braid B.toContext := (full B d).stone rim

local notation "before" => Braid.X (l.jewel B d n s)

@[reducible] def crown : Braid B.toContext :=
  ⟨_, (l.jewel B d n s).valid.adjust Place.two⟩

local notation "after" => Braid.X (l.crown B d n s)

lemma renew : Renew (l.jewel B d n s) (l.crown B d n s) :=
  ⟨Ribbon.Reset.adjust ..⟩

lemma wid (j) : (before).width j = b₀ :=
  (B.width_nominal (rim).val j).trans B.width

lemma mass (j) : ((before).star.spoke j).mass = (l.hem d).mass :=
  Spoke.mass_const _

lemma increase : (before).width ≤ (before).target := by
  intro j
  by_cases h : j ∈ (before).leaves
  · rw [Ribbon.target_leaf _ h, mass, wid]
    exact d.endpoint_gap.le.trans (Window.mass_mono (l.bigger d))
  exact (Ribbon.target_off _ h).ge

lemma above (j) : B.R.ref ≤ (after).base j :=
  Ribbon.le_reset _ Place.two (l.increase B d n s) j

lemma nominal (j) (h : j ∉ (after).leaves) : (after).base j = B.R.ref :=
  (before).reset_of_eq Place.two _ ((before).target_off h)

lemma funds :
    (after).Funds (fun _ => l.loss d.toHorizon) (fun _ => l.loss d.toHorizon) :=
  fun _ _ => l.allowance d.toHorizon

@[reducible] def scene : Panorama B d n :=
  ⟨l.abbey B d n, l.aileron B d n⟩

abbrev white (Y : Primary) :=
  Prism.pair (Button.Diagonal.shade Y) (Button.Diagonal.shade Y)

abbrev ink (Y : Primary) :=
  Prism.pair (white Y) (Prism.pair (Dance.ink Y) (white Y))

abbrev expand (r : Entry d.S Y) : Prism Y (white Y) d (Dance.basepoint B d n s) (l.crown B d n s) :=
  ((l.aileron B d n s).push r).comp (((l.renew B d n s).diagonal d).prism r)

abbrev shrink (r : Entry d.S Y) : Prism Y (white Y) d (l.crown B d n s) (Dance.basepoint B d n s) :=
  (((l.renew B d n s).symm.diagonal d).prism r).comp ((l.aileron B d n s).pull r)

lemma rollback (r : Entry d.S Y) :
    RollsBack (l.expand B d n s r) (l.shrink B d n s r) :=
  ((l.aileron B d n s).rollback r).comp ((l.renew B d n s).rollback d r)

variable (t : Center n)

abbrev ray (a : d.Tags) (r : Entry d.S Y) :
    Prism Y (ink Y) d (l.crown B d n s) (l.crown B d n t) :=
  (l.shrink B d n s r).comp
    ((Dance.raw B d n s t a r).comp (l.expand B d n t r))

lemma whole (r : Entry d.S Y) :
    ∑ a, (l.ray B d n s t a r).coeff.port = (l.scene B d n).entry ⟨Y, r⟩ s t := by
  change ∑ a, (l.shrink B d n s r).coeff.port ≫ (Dance.raw B d n s t a r).coeff.port ≫
    (l.expand B d n t r).coeff.port = _
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, Dance.sum_port]
  rfl

end Edging.Lace

namespace Edging.Lace
open Dance

variable (l : Lace) (B : Basin) (d : I → Port) (n : I → ℤ)
  (hn : Poly (reach d) (year n)) (s : ∀ i, Center (n i))

@[reducible] def prior : Trials (full B ∘ d) := fun i => Panorama.base B (d i) (n i) (s i)

@[reducible] def wider : Trials (full B ∘ d) := fun i => l.abbey B (d i) (n i) (s i)

@[reducible] def jewels (i) := l.jewel B (d i) (n i) (s i)

@[reducible] def crowns (i) := l.crown B (d i) (n i) (s i)

lemma widen_fit {u} (ht : Lin u (reach d)) (hy : Lin u (year n)) :
    Slice.Test.Fit u (l.wider B d n s) :=
  .of_leaf
    (Long.Setting.stock_fit (n:=n) (settings B d) hy ht (stock B d n s)).card
    ((l.light.comp (fun x => d (Sigma.fst x))).mono (ht.comp Sigma.fst))

include hn

lemma swims : Swims (year n) (prior B d n s) :=
  let h := floats B d n hn s
  ⟨h.climbs.incl (fun i => (d i).cove_le B),
    fun e he => (h.floats e he).incl (fun _ => (d _).cove_le B)⟩

lemma wider_swims : Swims (year n) (l.wider B d n s) :=
  ⟨.of_leaf (swims B d n hn s).climbs.card
      (l.light.control.comp (fun x => d (Sigma.fst x))),
    fun e he => l.widen_fit B (d ∘ e) (n ∘ e) (fun _ => s _) (.refl _) he⟩

lemma firm : Firm d (l.crowns B d n s) :=
  (l.wider_swims B d n hn s).firm.adjust (v:=fun _ => Place.two) (.const ..)

variable (r : ∀ i, Entry (d i).S Y)

lemma resize :
    Static (year n) (fun i => l.expand B (d i) (n i) (s i) (r i)) ∧
    Static (year n) (fun i => l.shrink B (d i) (n i) (s i) (r i)) :=
  let x := l.wider_swims B d n hn s
  let y := l.firm B d n hn s
  let g := decor (swims B d n hn s) x (fun i => l.aileron B (d i) (n i) (s i))
    (fun _ => box ..) r
  ⟨g.1.comp (Renew.static x.firm y (fun _ => l.renew ..) _ r),
    (Renew.static y x.firm (fun _ => (l.renew ..).symm) _ r).comp g.2⟩

omit hn in
lemma polished {u} (ht : Lin u (reach d)) (hy : Lin u (year n)) :
    Polished B.toContext (reach d) u (fun i => (l.crowns B d n s i).X) where
  toSkinny :=
    have h : Ribbon.Skinny B.toContext u (fun i => (l.jewels B d n s i).X) :=
      (l.widen_fit B d n s ht hy).nominal_skinny B.toContext
        (fun i => (l.wider B d n s i).property.1)
    h.adjust (v:=fun _ => Place.two) (.const ..)
  critical _ := Ribbon.critical_adjust _ _
  loss := ⟨_, l.flat.comp (fun i => (d i).toHorizon), fun _ => l.loss_nonneg _, fun _ => l.funds B _ _ _⟩
  over _ := l.above B _ _ _
  nominal _ := l.nominal B _ _ _
  unit _ := rfl

lemma bright : Bright d (annual d n) (l.crowns B d n s) :=
  have t : Lin (annual d n) (reach d) := (Lin.refl _).of_le' fun i =>
    (abs_of_pos (d i).pos).le.trans (le_add_of_nonneg_right (abs_nonneg _))
  have y : Lin (annual d n) (year n) := (Lin.refl _).of_le' fun i =>
    le_add_of_nonneg_left (d i).pos.le
  ⟨t, l.firm B d n hn s, l.polished B d n s t y⟩

lemma tone (t : ∀ i, Center (n i)) (a : ∀ i, (d i).Tags) :
    Tone (year n)
      (fun i => early B (d i) (n i) (s i) (t i) (a i))
      (fun i => late B (d i) (n i) (s i) (t i) (a i))
      1 (fun i => l.ray B (d i) (n i) (s i) (t i) (a i) (r i)) :=
  .pre (l.resize B d n hn s r).2
    ((Dance.tape B d n hn s t a r).post (l.resize B d n hn t r).1)

end Edging.Lace

open Dance

lemma Season.growth {d : I → Port} {n : I → ℤ} (h : Season d n) : Poly (reach d) (year n) :=
  ((Poly.refl _).pow 2).of_le' h

def Edging.Lace.license (l : Lace) (B : Basin) (Y : Primary) :
    License (l.scene B) Y where
  A := (Unit × Unit) × Wheel × Unit × Unit
  m := Edging.Lace.ink Y
  a := early B
  b := late B
  lower _ _ _ _ _ := (quality B _ _ _ _ _).gap
  upper _ _ _ _ _ := (quality B _ _ _ _ _).tight
  ray d y n i j t := l.ray B d n i j t y
  whole d y n i j := l.whole B d n i j y
  bright h := l.bright B _ _ h.growth
  tone h y s := l.tone B _ _ h.growth s y

theorem licensed (B : Basin) : ∃ p : FleetPlan B, ∀ Y : Primary, Nonempty (License p Y) :=
  lace.elim fun l => ⟨l.scene B, fun Y => ⟨l.license B Y⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
