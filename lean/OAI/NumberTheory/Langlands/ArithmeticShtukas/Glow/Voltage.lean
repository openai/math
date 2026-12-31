module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Windup
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Coupon
import OAI.NumberTheory.Langlands.Cuts.TExact.TExactCoh
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Issuing credit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory LatticeModifications DG

local notation "o" => (-1/2 : ℝ)

lemma Earns.display {C D : TriCat.{0}} {P : Price C} {Q : Price D}
    {X Y Z} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : Earns P f g)
    {F : C ⥤ D} [F.Additive] (d : P.Display Q F) :
    Earns Q (F.map f) (F.map g) := by
  have k : P.TExact o Q.toCuts o F :=
    ⟨d.exact,fun _ x => ⟨d.high_iff.mpr x.1,d.low_iff.mpr x.2⟩⟩
  exact (Wins.map w k.heart_exact).step _ _ _ (IsoA.hom_epic _)
    (k.coh.natural (C.packMor f)) (k.coh.natural (C.packMor g))

variable {C : DGCat.{0}} [Stable C] {D : TriCat.{0}} {P : Price C.triCat} {Q : Price D}
    {H : C.Obj ⥤ D} [H.Additive] {V : DGCat.{0}}
    {A T : V.Obj ⥤ C.Obj} {β : A ⟶ T}

lemma Earns.relief (d : P.Display Q H)
    (m : Collapse.Mark V) (x : V.Obj) {y} (f : x ⟶ y)
    (u : ∃ i : m.obj x ≅ y, m.arrow x ≫ i.hom = f)
    (w : Earns P (β.app y) (T.map f)) :
    Pump.Relief Q (Functor.whiskerRight β H) m x := by

  obtain ⟨i,rfl⟩ := u
  have e : Earns P (β.app (m.obj x)) (T.map (m.arrow x)) :=
    w.step (A.map i.inv) (𝟙 _) (T.mapIso i.symm) (β.naturality _).symm (by
      change _ ≫ T.map i.inv = _
      rw [← T.map_comp,Category.assoc,i.hom_inv_id,Category.comp_id,Category.id_comp])
  exact e.display d

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

namespace Festival

variable (t : d.Festival p q K)

/-- Played seed frame. -/
abbrev frame (y) := (actor t.rhs.t).obj y

/-- The active arrow of the frame. -/
abbrev cue (y) := (t.frame y).cash t.k

/-- Flashed through r then R. -/
abbrev negative (y) := (t.r.post t.R.rep).plays.obj ((d.stock q).obj y)

set_option backward.isDefEq.lazyProjDelta false

lemma photo (y) : (t.negative y).cash t.k = t.flash y :=
  atV_postMap t.R.rep (t.r.cash t.k) _

lemma frame_projects (y) :
    Nonempty ((t.frame y).map (d.showRep q t.b).h ≅ t.negative y) :=
  ⟨Graph.Rep.isoAt t.rhs.flashes.some.symm _⟩

abbrev sparkMap (y) := Wire.send d.page.h (t.cue y)

variable [RoofLaw] [CoinLaw] [MintLaw] [BUP.Law] {t} {y : d.Seed q} {X : d.Pack q}

omit [BUP.Law] in
private lemma src_tgt (h : d.positive q t.c y X) :
    d.core.ok ((t.frame y).src.ob (cell X)) ∧
      d.core.ok ((t.frame y).tgt.ob (cell X)) := by
  obtain ⟨w⟩ := t.rhs.passage
  exact ⟨Metal.ok.iso (d.mint.lift _).2 (Row.srcIso (w.i y X h)),
    Metal.ok.iso (d.mint.lift _).2 (Row.tgtIso (w.i y X h))⟩

private lemma src_high (h : d.positive q t.c y X) :
    d.paper.price.High (-1) (d.page.obj ((t.frame y).src.ob (cell X))) :=
  d.view_page.high_iff.mpr (d.core.price.high_mono (src_tgt h).1.1 (by norm_num))

private lemma tgt_high (h : d.positive q t.c y X) :
    d.paper.price.High (-1/2) (d.page.obj ((t.frame y).tgt.ob (cell X))) :=
  d.view_page.high_iff.mpr (src_tgt h).2.1

variable [ReliefAPI] [Test.PushLaw]

private lemma uncage (e : d.Q.E)
    (h : d.positive q t.c y X) (k : d.positive q t.c y (easier X e.val))
    (c : Collects t.stock t.j t.k _ _ (slip y X e.val)) :
    Pump.Relief d.paper.price (t.sparkMap y) (d.gap q e) (cell X) := by
  have r := t.twin.rhs
  obtain ⟨w⟩ := t.rhs.passage
  exact Earns.relief (β := (underlying ..).map (t.cue y))
    d.view_page _ _ _ (r.elastic e X)
    (w.rebate (ReliefAPI.bends r.basic).toLeans d.heart.master.toGood
      e.val e.property h k c)

variable (t)

/-- Voltage available over a whole thick set, for small amounts
of relief of any packet. -/
private theorem outlet :
    ∃ R ε : ℚ, 0 < ε ∧ ∀ y v, Thick R v y →
      ∀ a : ℚ≥0, (a:ℚ) ≤ ε →
        ∀ X, labels X = v • d.beam - (a:ℚ) • d.unwind t.e →
          d.positive q t.c y X ∧
          Pump.Relief d.paper.price (t.sparkMap y) (d.punch q t.e a) (cell X) := by
  obtain ⟨_,j,l⟩ := t.pitch
  obtain ⟨_,_,op⟩ := t.bank
  obtain ⟨R,ε,b,w⟩ :=
    voucher t.twin.rhs t.e j.le l t.bond t.sat t.c (fun _ _ h => (op _ _ h).2)
  refine ⟨R,ε,b,fun y v g a h X e => ?_⟩
  obtain ⟨width,yaw⟩ := labels_slant _ _ _ _ e
  obtain ⟨m,n,p⟩ := w y X (g.big width) a a.2 h _ yaw rfl
  exact ⟨m,uncage _ m n p⟩

theorem power {k} (g : 0 ≤ k) : t.Power (d.punch q t.e) k := by
  obtain ⟨R,ε,b,p⟩ := outlet t
  refine ⟨R+k,fun v y h => ?_⟩
  have thick {u : ℚ} (l : v-k ≤ u) : Thick R u y :=
    fun i => (mul_le_mul_of_nonneg_right (by linarith : R-u ≤ R+k-v)
      (t.twin.rhs.1 i).le).trans (h i)
  obtain ⟨i⟩ := t.frame_projects y
  rw [← t.photo]
  refine ⟨_,_,t.cue y,Row.srcIso i,Row.tgtIso i,i.hom.comm _,?_,ε,b,?_⟩
  · intro X h
    apply src_high
    exact (p y v (thick (sub_le_self _ g)) 0 (by simpa using b.le) X
      (by simpa using h.1)).1
  · intro u l _ a h X w _
    obtain ⟨k,v⟩ := p y u (thick l) a h X w
    exact ⟨tgt_high k,v⟩

end Festival
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

namespace Festival

variable [MintLaw] [PackLaw] [Test.PushLaw] [ReliefAPI]
    [Forge.DialLaw] [Test.RFLaw] [RoofLaw] [Teller.AngleLaw]
    [DayLaw] [SealLaw] [Shuttle.TicketLaw] [CoinLaw]
    [Teller.DepositLaw] [CastLaw]
    {t : d.Festival p q K}

theorem sound {W} {a : ℚ≥0} (h : t.Released (d.punch q t.e a) W) : t.Audible W := by
  obtain ⟨_,k,l⟩ := t.pitch
  have e := t.twin.rhs.ear t.b
  exact audible (e.slim t.twin.rhs t.rhs.ticket) e
    (t.twin.rhs.motor t.e k.le l)
    (t.power (mul_nonneg (mul_nonneg (by norm_num) a.2) k.le)) h

open Sweep Probe

variable [FadeAPI] [FundingAPI] {a : ℚ≥0}
    {n : ℕ} {w : Col → ℚ} {m : d.Q.Yaw} (v : d.Vessel p q n w m)
    {k : Spar (d.ed q)} {e : ℚ} {p₀ : 0 ≤ e}
    {u : d.viewPan p q n}
    {x₀ : Vtx n → d.F → ℝ}
    {h : Footage (Vtx n) t.src.C t.tgt.C}

/-- The jumping-film criterion for detection at this festival. -/
theorem finale (s : Shine)
    (pr : v.Screen k u p₀) (l : k.fee e = m) (tour : ReelTour u x₀ h)
    (release : t.Released (d.punch q t.e a) (h.ob (Die.weight n)))
    (b : t.Refund (h.ob (Die.weight n))) :
    t.goal :=
  t.deliver v s
    ((t.twin.lhs.ear t.a).slim t.twin.lhs t.lhs.ticket)
    ((t.twin.rhs.ear t.b).slim t.twin.rhs t.rhs.ticket)
    pr l tour b (sound release)

end Festival
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end
