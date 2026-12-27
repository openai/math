module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Basin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Residual

/-!
# Reference horizontal uniqueness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 P3 SharedCat

structure Network (m : Msg) (h : Cut ℝ) (width : ℝ) where
  ℓ : Nat.Primes
  toUnit : m.ToUnit
  residual : toUnit.Residual ℓ
  F : Level
  short : Function.FactorsThrough (m.ρ ℓ) F.res
  fleet : Fleet m.A m.p F width h

variable {m : Msg} {h : Cut ℝ} {width : ℝ}
variable {C : Context} {W : WX C} [Subsingleton W.α]

namespace Network

open Filter

lemma setup (toUnit : m.ToUnit) (test : ∃ ℓ, toUnit.Residual ℓ) (width : ℝ) :
    ∃ h : Cut ℝ, (1 : ℝ) ≤ h.val ∧ Nonempty (Network m h width) ∧
      ∃ w : ℝ, 0 ≤ w ∧ ∀ s c, ∃ a : Cable m h s c,
        a.z = Real.log (s.val + Real.exp c) + w ∧ width < a.E.val.nu := by
  obtain ⟨ℓ,res⟩ := test
  obtain ⟨F,short⟩ := m.level ℓ
  obtain ⟨E,mass,b,-⟩ := runway F width
  obtain ⟨h,ge,⟨f⟩,g⟩ := ((eventually_ge_atTop 1).and
    ((Fax.fleet m.A m.p F width).and (b.landing m.A m.p (le_max_right 0 _)))).exists
  refine ⟨⟨h, zero_le_one.trans ge⟩,ge,⟨⟨ℓ,toUnit,res,F,short,f⟩⟩,_,le_max_left 0 (Beam.low E 0),fun s c => ?_⟩
  obtain ⟨a,ha,r,B,e⟩ := g s.2 c
  refine ⟨⟨_,?_,⟨_,e.edge⟩,⟨r,e.fare⟩,B,e⟩,rfl,mass.trans_eq (nu_pan E ha).symm⟩
  exact le_add_of_le_of_nonneg
    ((Real.log_exp c).symm.le.trans (Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_left s.2)))
    (le_max_left ..)

variable (n : Network m h width)

abbrev ports := Slots n.F m.p

def cable (b : n.ports) : Cable m h h 0 :=
  let k := n.fleet.path b
  ⟨k.c,k.cutoff,⟨k.E,k.flight.edge⟩,⟨k.r,k.flight.fare⟩,k.B,k.flight⟩

lemma mass : width < (n.cable none).E.val.nu := n.fleet.mass

abbrev probe (k : W.α) : W.Probe := .mk k n.ℓ 1

abbrev Armed (d) := ∀ b, (n.cable b).Armed d

lemma arm : ∀ᶠ d in clears, n.Armed d :=
  eventually_all.mpr fun _ => Cable.arm _

section
omit [Subsingleton W.α]
variable (k : W.α)

lemma ne : (n.probe k).p ≠ m.p := n.residual.1

lemma red_color : m.Color (n.probe k).sense (n.cable none).E 1 :=
  fun z hz => show m.ρ n.ℓ z.g = 1 from
    (n.short (show n.F.res z.g = n.F.res 1 from (n.fleet.red z hz).trans
      (map_one _).symm)).trans (map_one _)

open Common

abbrev blue (a : n.F.G) (g : GalAbs ℚ_[m.p]) : n.ports :=
  some (a, ⟨_,g,rfl⟩)

lemma blue_color (a : n.F.G) (t : GQ) (ht : n.F.res t = a) (g) :
    m.Color (n.probe k).sense (n.cable (n.blue a g)).E
      (m.ρ n.ℓ (t * (ratPlace m.p).loc g * t⁻¹)) :=
  fun z hz => @n.short z.g (t * (ratPlace m.p).loc g * t⁻¹)
      (by rw [map_mul,map_mul,map_inv,ht]; exact n.fleet.hue a ⟨_,g,rfl⟩ z hz)
end

variable (k : W.α) (t : W.T)
  {X : Obj (n.probe k).sense.P}

abbrev line (i : W.I) := (m.line i h).page (n.probe k)

abbrev Sign (X : Obj (n.probe k).sense.P) (i : W.I) :=
  X ⟶ (n.line k i).sec ((n.probe k).tw W.dial t) (m.word i 0)

lemma ear (i : W.I) : m.Ear (n.line k i) i :=
  m.line_ear i h (n.ne k)

variable {k t} {i j : W.I}

def observe (x : n.Sign k t X i) : m.Row (Msg.k n.ℓ) →+ (X ⟶ (n.line k i).sec ((n.probe k).tw W.dial t) 1) :=
  (n.ear k i).vector _ 0 x

def feed (x : n.Sign k t X i) {v} (e : (n.line k i).Edge v) :
    m.Row (Msg.k n.ℓ) →+ (X ⟶ v.sec ((n.probe k).tw W.dial t) 1) :=
  (Preadditive.rightComp _ ((e.turn _).hom 1)).comp (n.observe x)

lemma feed_π (x : n.Sign k t X i)
    (hx : x ≫ n.toUnit.π (m.line i h) i t 0 (n.probe k) = 0)
    {v} (e : (n.line k i).Edge v) :
    n.feed x e (n.toUnit.πMatrix.castInt _) = 0 := by
  have l : n.observe x (n.toUnit.πMatrix.castInt _) = 0 := (n.ear k i).row_π_zero _ _ n.toUnit x hx
  change (n.observe x _) ≫ _ = 0
  rw [l,Limits.zero_comp]

variable (ne : i ≠ j)

abbrev berth (k : W.α) (b) := ((n.cable b).berth ne).page (n.probe k)

lemma via (k : W.α) (b) : (n.line k j).Edge (n.berth ne k b) :=
  ((n.cable b).via_short ne).sense _

lemma reach (k : W.α) (b) : (n.line k i).Edge (n.berth ne k b) :=
  (((n.cable b).route ne).reach m h).sense _

variable (x : n.Sign k t X j) (y : n.Sign k t X i)

structure Test : Prop where
  proj : y ≫ n.toUnit.π (m.line i h) i t 0 (n.probe k) = 0
  eq (b : n.ports) :
    x ≫ (n.cable b).left ne t (n.probe k) = y ≫ (n.cable b).right ne t (n.probe k)

lemma feed_next {v w} (e : (n.line k i).Edge v) (l : v.Edge w) (u) :
    n.feed y e u ≫ (l.turn _).hom 1 = n.feed y (e.trans l) u := by
  change (n.observe y u ≫ _) ≫ _ = _
  rw [Category.assoc,Page.Turn.hom_trans]
  rfl

lemma feed_eq {v} (e : (n.line k i).Edge v) (u) :
    n.feed y e u = y ≫ m.row (n.line k i) ((n.probe k).tw W.dial t) i 0 u ≫ (e.turn _).hom 1 := by
  rw [← Category.assoc]; rfl

private lemma compare (test : n.Test ne x y) (b : n.ports) {B : Matrix m.shape m.shape (Msg.k n.ℓ)}
    (color : m.Color (n.probe k).sense (n.cable b).E B) {v} (e : (n.berth ne k b).Edge v)
    (u : m.Row (Msg.k n.ℓ)) :
    n.feed x ((n.via ne k b).trans e) (u * B) = n.feed y ((n.reach ne k b).trans e) u := by
  rw [← feed_next _ _ (n.via ne k b) e,← feed_next _ _ (n.reach ne k b) e]
  apply congrArg (· ≫ (e.turn _).hom 1)
  rw [feed_eq,feed_eq]
  exact (n.cable b).echo ne (t := t) (n.ne k) color (x := x) (y := y) (test.eq b) u

private lemma red_eq (test : n.Test ne x y)
    {v} (e : (n.berth ne k none).Edge v) (u : m.Row (Msg.k n.ℓ)) :
    n.feed x ((n.via ne k none).trans e) u = n.feed y ((n.reach ne k none).trans e) u := by
  simpa only [Matrix.mul_one] using n.compare ne x y test none (B := 1) (n.red_color k) e u

lemma clip (k : W.α) (a : n.F.G) : (n.berth ne k none).Edge
    (((n.cable none).route ne).sector m h (n.probe k) (basin m.p a)) :=
  ((n.cable none).route ne).clip m h (n.probe k) _

lemma cross (k : W.α) (a g) : (n.berth ne k (n.blue a g)).Edge
    (((n.cable none).route ne).sector m h (n.probe k) (basin m.p a)) :=
  ((n.cable none).route ne).cross m h (n.probe k) ((n.cable (n.blue a g)).route ne)
    (n.fleet.cross a ⟨_,g,rfl⟩)

private lemma silent (test : n.Test ne x y) (a) (u) :
    n.feed y ((n.reach ne k none).trans (n.clip ne k a)) u = 0 := by
  obtain ⟨r,hr⟩ := n.F.surjective_res a
  refine n.residual.annihilate _ r (n.feed_π y test.proj _) ?_ u
  intro g v
  exact (n.red_eq ne x y test (n.clip ne k a) _).symm.trans
    (n.compare ne x y test _ (n.blue_color k a r hr g) (n.cross ne k a g) v)

lemma feed_zero (test : n.Test ne x y) (u) :
    n.feed y (n.reach ne k none) u = 0 :=
  ((n.cable none).route ne).sector_detect m h (n.probe k) n.F _ (fun a =>
    (n.feed_next y (n.reach ne k none) (n.clip ne k a) u).trans (n.silent ne x y test a u))

theorem detect (test : n.Test ne x y)
    (s : Mono (((((n.cable none).route ne).reach m h).turn t).ink 1)) : y = 0 := by
  apply (n.ear k i).row_zero _ _ y
  intro u
  have p : Mono (((n.reach ne k none).turn ((n.probe k).tw W.dial t)).hom 1) :=
    ((((n.cable none).route ne).reach m h).turn t).sensor_mono s _
  rw [← cancel_mono (((n.reach ne k none).turn ((n.probe k).tw W.dial t)).hom 1),
    Limits.zero_comp]
  exact n.feed_zero ne x y test u

end Network
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
