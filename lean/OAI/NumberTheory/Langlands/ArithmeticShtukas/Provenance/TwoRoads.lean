module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.LiftOff
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Routes

/-!
# The two roads from the singleton

From a singleton through the moved singleton to the moved mixer
is the same as through the mixer to the moved mixer.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

variable {F : Type} [Field F] [NumberField F] {g : Config F} {L : Ac.{0}} [Tensor L]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable [Evaluators K] [Serre.Available.{0}] {G : GGov g L}
variable {R : RGov g K L} {u : Traffic R G (loose g)} {S : Finset Nat.Primes} {q : Fuel}
variable {D : Depot L} {p : Spark g} {z : Fin g.n → ZF K g.ι}

omit [Serre.Available] in
private lemma rolled {i i' : G.Pad mainU} {x y : Parlor g}
    (hi : OpenPad G x i) (hi' : OpenPad G y i')
    (name : i.name = i'.name) (e : x.shape = y.shape) :
    ∃ w, i' = i.roll (.id mainU) w := by
  obtain ⟨f,t,n,w⟩ := i'
  have eq : f = i.pal := hi'.face.trans <| e.symm.trans hi.face.symm
  have eq' : t = i.tempo := hi'.time.2.trans hi.time.2.symm
  have eq'' : n = i.name := name.symm
  subst f t n
  exact ⟨w,rfl⟩

variable [CableKit] [Theme.GrowLaw]
variable (high : GUp G q (loose g)) (l : D.BasicLaw)
variable {j i j' i' : G.Pad mainU}
include high l

theorem two_roads (a : u.Open S) {board board'}
    (b : OnBoard G D p j i board)
    (b' : OnBoard G D (translated p z) j' i' board')
    (hj : Flies z (motor u z) {p.hub} j j')
    (hi : Flies z (motor u z) p.face i i') :
    CommSq board (D.emit (motor u z) {p.hub} j.data j'.data)
      (D.emit (motor u z) p.face i.data i'.data) board' := by
  obtain ⟨wj,rfl⟩ := rolled b.src b'.src hj.name rfl
  obtain ⟨wi,rfl⟩ := rolled b.dst b'.dst hi.name rfl
  have c := crossing high a (twine p z) b.dst.allowed b'.dst.allowed
    b.src.allowed.nonempty b.edge.sub
  have d := fit_extension high b.src b.dst.allowed b.edge
  have d' := fit_extension high b'.src b'.dst.allowed b'.edge
  have r : (motor u z).Boarded (G.gPatch (shifted p z).toRamp) i wi :=
    ⟨b'.dst.member.2,hi.air.links⟩
  have sq := (c.channel l).square (n := wj) ⟨d,b.src.time⟩ ⟨b.dst.fits b.edge.sub,b.dst.time⟩
    ⟨d'.works,hj.air.links⟩ r (by rw [b.src.time.2,b.dst.time.2])
  have small := c.air ⟨b.dst.fits b.edge.sub,b.dst.time⟩ r
  have sq' := l.air.enter small hi.air (b.gate (safe_rank high) l) (b'.gate (safe_rank high) l)
  rw [b.eq_inc l high,b'.eq_inc l high]
  exact sq.horiz_comp sq'

theorem front_iff (a : u.Open S) (s : FullLicense G D) {board f} :
    Front G D p j i board z (motor u z) f ↔ Travels G D p j i board z (motor u z) f := by
  constructor
  · rintro ⟨b,g,h,j',i',board',b',hj,hi,back,k,e⟩
    exact ⟨b,g,h,i',b'.dst,hi.name,hi.air,back,k,
      e.trans ((two_roads high l a b b' hj hi).w_assoc _).symm⟩
  · rintro ⟨b,g,h,i',open',name',air',back,k,e⟩
    obtain ⟨j',board',b',hj⟩ := lift_off high a l s b.src open'
    exact ⟨b,g,h,j',i',board',b',hj,⟨name',air'⟩,back,k,
      e.trans ((two_roads high l a b b' hj ⟨name',air'⟩).w_assoc _)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
