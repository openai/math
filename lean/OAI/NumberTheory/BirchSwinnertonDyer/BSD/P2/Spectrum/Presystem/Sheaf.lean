module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Presystem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sheafify
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Product

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

/-!
# Sheafified output

Pass from a presystem to its sheafification. Transfer of entropy values
is direct: a packed section locally has preimages, two such agree locally;
witness and killing cost in the presystem then identify length by `cost_bind`.
No saturation is required *in this step*.
-/

namespace Presystem

open Ops CategoryTheory Probe

variable {d : Type} [Fintype d] {P : Shifts d} {Q : Probe.{0}} (s : Presystem P Q)
variable {U V : Q.C}

attribute [local instance] Presystem.mul

private def Y : Q.RAb := s.X.assoc s.reduced

private def emb : PreAb.Hom s.X s.Y.toPreAb := s.X.assocUnit s.reduced

private theorem loc : PreAb.LocIso s.emb := s.X.locIso_assocUnit _

private def pairEmb : Pre.Hom (s.X.toPre.prod s.X.toPre) (s.Y.toPre.prod s.Y.toPre) :=
  ⟨fun x => (s.emb x.1, s.emb x.2), fun _ _ => Prod.ext
    (s.emb.natural ..) (s.emb.natural ..)⟩

private theorem pair_loc : Pre.LocIso s.pairEmb where
  surj := by
    intro U x
    apply ((s.loc.surj x.1).and (s.loc.surj x.2)).mono
    rintro V f ⟨⟨a,h⟩,⟨b,k⟩⟩
    exact ⟨(a,b),Prod.ext h k⟩
  inj := by
    intro U x y e
    have h : s.emb x.1 = s.emb y.1 := congrArg Prod.fst e
    have k : s.emb x.2 = s.emb y.2 := congrArg Prod.snd e
    exact ((s.loc.inj h).and (s.loc.inj k)).mono fun _ a => Prod.ext a.1 a.2

private def mulMap : Pre.Hom (s.X.toPre.prod s.X.toPre) s.Y.toPre where
  app x := s.emb (x.1 * x.2)
  natural f x := by rw [s.emb.natural, s.res_mul]; rfl

private def mulDesc : Pre.Hom (s.Y.toPre.prod s.Y.toPre) s.Y.toPre :=
  s.pair_loc.desc s.Y.sheaf s.mulMap

private def mulY (x y : s.Y U) : s.Y U := s.mulDesc (x,y)

private theorem mulY_emb (x y : s.X U) :
    s.mulY (s.emb x) (s.emb y) = s.emb (x * y) :=
  s.pair_loc.desc_apply s.Y.sheaf s.mulMap (x,y)

private theorem res_mulY (f : V ⟶ U) (x y : s.Y U) :
    s.Y.res f (s.mulY x y) = s.mulY (s.Y.res f x) (s.Y.res f y) :=
  s.mulDesc.natural f (x,y)

private theorem commY (x y : s.Y U) : s.mulY x y = s.mulY y x := by
  apply s.Y.sheaf.sep
  apply ((s.loc.surj x).and (s.loc.surj y)).mono
  rintro V f ⟨⟨a,h⟩,⟨b,k⟩⟩
  simp only [s.res_mulY, ← h, ← k, s.mulY_emb, s.comm a]

private theorem assocY (x y z : s.Y U) :
    s.mulY (s.mulY x y) z = s.mulY x (s.mulY y z) := by
  apply s.Y.sheaf.sep
  apply (((s.loc.surj x).and (s.loc.surj y)).and (s.loc.surj z)).mono
  rintro V f ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,⟨c,l⟩⟩
  simp only [s.res_mulY, ← h, ← k, ← l, s.mulY_emb, s.assoc]

private theorem distribY (x y z : s.Y U) :
    s.mulY (x+y) z = s.mulY x z + s.mulY y z := by
  apply s.Y.sheaf.sep
  apply (((s.loc.surj x).and (s.loc.surj y)).and (s.loc.surj z)).mono
  rintro V f ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,⟨c,l⟩⟩
  simp only [s.res_mulY, s.Y.res_add, ← h, ← k, ← l, s.mulY_emb,
    ← s.emb.app_add, s.distrib]

private theorem squareY {x : s.Y U} (h : s.mulY x x = 0) : x = 0 := by
  apply s.Y.sheaf.sep
  apply (s.loc.surj x).bind
  rintro V f ⟨a,e⟩
  have k : s.emb (a * a) = s.emb 0 := by
    rw [← s.mulY_emb, e, ← s.res_mulY, h, s.Y.res_zero, s.emb.app_zero]
  apply (s.loc.inj k).mono
  intro Z g t
  rw [s.res_mul, s.X.res_zero] at t
  rw [s.Y.res_zero, s.Y.res_comp, ← e, s.emb.natural, s.square t, s.emb.app_zero]

private def actY (p : P.Poly) : s.Y ⟶ s.Y :=
  PreAb.assocMap s.reduced s.reduced (s.act p)

private theorem actY_emb (p : P.Poly) (x : s.X U) :
    s.actY p (s.emb x) = s.emb (s.act p x) :=
  PreAb.assocMap_assocUnit s.reduced s.reduced (s.act p) _

private theorem actY_ext (f g : s.Y ⟶ s.Y)
    (h : ∀ {U} (x : s.X U), f (s.emb x) = g (s.emb x)) : f = g :=
  s.loc.surj.ext s.Y.sheaf _ _ h

private theorem addY (p q) : s.actY (p + q) = s.actY p + s.actY q := by
  apply s.actY_ext
  intro U x; rw [RAb.add_apply, s.actY_emb, s.actY_emb, s.actY_emb, s.act_add, s.emb.app_add]

private theorem oneY : s.actY 1 = 𝟙 _ := by
  apply s.actY_ext
  intro U x; rw [RAb.id_apply, s.actY_emb, s.act_one]

private theorem act_mulY (p q) : s.actY (p*q) = s.actY q ≫ s.actY p := by
  apply s.actY_ext
  intro U x; rw [RAb.comp_apply, s.actY_emb, s.actY_emb, s.actY_emb, s.act_mul]

private theorem relY (e) : s.actY (P.rel e) = 0 := by
  apply s.actY_ext
  intro U x; rw [RAb.zero_apply, s.actY_emb, s.rel, s.emb.app_zero]

private theorem multiplierY (p) (x y : s.Y U) :
    s.actY p (s.mulY x y) = s.mulY (s.actY p x) y := by
  apply s.Y.sheaf.sep
  apply ((s.loc.surj x).and (s.loc.surj y)).mono
  rintro V f ⟨⟨a,h⟩,⟨b,k⟩⟩
  simp only [(s.actY p).natural, s.res_mulY, ← h, ← k, s.mulY_emb, s.actY_emb, s.multiplier]

private def packet (b : Band d) : s.Y.Part :=
  RAb.Part.localize (fun x => ∃ a, s.W b a ∧ s.emb a = x) (fun {_} => ⟨0,s.zero _ _,s.emb.app_zero⟩)

variable {a b : Band d}

private theorem packed {x : s.Y U} (h : s.packet b x) :
    Loc (fun f => ∃ y, s.W b y ∧ s.emb y = s.Y.res f x) := h

private theorem packet_emb {x : s.X U} (h : s.W b x) : s.packet b (s.emb x) :=
  Loc.pure fun f => ⟨_,s.res f h,(s.emb.natural f _).symm⟩

private theorem mono_packet : Monotone s.packet := by
  intro a b hab U x h
  apply (s.packet b).of_loc
  apply (s.packed h).mono
  rintro V f ⟨y,hy,e⟩
  rw [← e]; exact s.packet_emb (s.mono hab hy)

private theorem packet_add {x y : s.Y U} (h : s.packet b x) (k : s.packet b y) :
    s.packet b (x + y) := by
  apply (s.packet _).of_loc
  apply ((s.packed h).and (s.packed k)).mono
  rintro V f ⟨⟨x,h,hx⟩,⟨y,k,hy⟩⟩
  rw [s.Y.res_add, ← hx, ← hy, ← s.emb.app_add]
  exact s.packet_emb (s.add h k)

private theorem packet_rat (q : ℚ) {x : s.Y U} (h : s.packet b x) :
    s.packet b (s.actY (algebraMap ℚ _ q) x) := by
  apply (s.packet _).of_loc
  apply (s.packed h).mono
  rintro V f ⟨y,k,e⟩
  rw [(s.actY _).natural, ← e, s.actY_emb]
  exact s.packet_emb (s.rat q k)

private theorem packet_mul {x y : s.Y U} (h : s.packet a x) (k : s.packet b y) :
    s.packet (a+b) (s.mulY x y) := by
  apply (s.packet _).of_loc
  apply ((s.packed h).and (s.packed k)).mono
  rintro V f ⟨⟨x,h,hx⟩,⟨y,k,hy⟩⟩
  rw [s.res_mulY, ← hx, ← hy, s.mulY_emb]
  exact s.packet_emb (s.prod h k)

private theorem packet_shift (l) {x : s.Y U} (h : s.packet b x) :
    s.packet (b.shift (P.shape l)) (s.actY (MvPolynomial.X l) x) := by
  apply (s.packet _).of_loc
  apply (s.packed h).mono
  rintro V f ⟨y,k,e⟩
  rw [(s.actY _).natural, ← e, s.actY_emb]
  exact s.packet_emb (s.shift l k)

private theorem upper (x : s.Y U) (hp : s.packet b x) :
    cost (fun f => s.Y.res f x = 0) ≤ ENNReal.ofReal b.mass := by
  rw [← zero_add (ENNReal.ofReal _), ← (s.packed hp).cost_zero]
  apply cost_bind
  rintro V f ⟨y,h,e⟩
  obtain ⟨A,g,hg,k⟩ := s.kill y h
  refine (cost_le g ?_).trans k
  rw [s.Y.res_comp, ← e, s.emb.natural, hg, s.emb.app_zero]

private theorem mass_packet (b) :
    h (s.packet b) ⊥ = ENNReal.ofReal b.mass := by
  refine le_antisymm (iSup_le fun _ => iSup_le fun x => iSup_le fun hp => s.upper x hp) ?_
  obtain ⟨U,x,hx,H⟩ := s.witness b
  refine le_iSup_of_le U (le_iSup_of_le (s.emb x) (le_iSup_of_le (s.packet_emb hx) ?_))
  apply le_cost
  intro V f eq
  change s.Y.res f (s.emb x) = 0 at eq
  rw [s.emb.natural, ← s.emb.app_zero] at eq
  rw [← zero_add (Q.loss f), ← (s.loc.inj eq).cost_zero, ← tsub_le_iff_right]
  apply le_cost
  intro A g hg
  rw [s.X.res_zero, ← s.X.res_comp] at hg
  exact tsub_le_iff_right.mpr ((H _ hg).trans (Q.loss_comp _ _))

private theorem meet_packet (a b) : s.packet (a ⊓ b) = s.packet a ⊓ s.packet b := by
  refine le_antisymm (le_inf (s.mono_packet inf_le_left) (s.mono_packet inf_le_right)) ?_
  rintro U x ⟨h,k⟩
  apply (s.packet _).of_loc
  apply ((s.packed h).and (s.packed k)).bind
  rintro V f ⟨⟨y,hy,e⟩,⟨z,hz,d⟩⟩
  apply (s.loc.inj (e.trans d.symm)).mono
  intro A g he
  rw [s.Y.res_comp, ← e, s.emb.natural]
  exact s.packet_emb (s.meet (s.res g hy) (he.symm ▸ s.res g hz))

private theorem cover (h : s.Covers) (x : s.Y U) :
    Loc (fun f => ∃ b, s.packet b (s.Y.res f x)) := by
  apply (s.loc.surj x).mono
  rintro V f ⟨y,e⟩
  rw [← e]
  exact (h y).imp fun _ => s.packet_emb

include s in
theorem output [Nonempty d] : Nonempty (ShapeOutput P Q) := by
  obtain ⟨t,ht⟩ := s.trim
  exact ⟨{
    nonempty := inferInstance
    X := t.Y
    mul := fun _ => ⟨t.mulY⟩
    comm := t.commY
    assoc := t.assocY
    distrib := t.distribY
    square := t.squareY
    res_mul := t.res_mulY
    act := t.actY
    act_add := t.addY
    act_one := t.oneY
    act_mul := t.act_mulY
    rel := t.relY
    multiplier := fun p => t.multiplierY p
    packet := t.packet
    mono := t.mono_packet
    packet_add := t.packet_add
    packet_rat := t.packet_rat
    packet_mul := t.packet_mul
    packet_shift := t.packet_shift
    mass := t.mass_packet
    meet := t.meet_packet
    cover := t.cover ht
  }⟩

end Presystem
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
