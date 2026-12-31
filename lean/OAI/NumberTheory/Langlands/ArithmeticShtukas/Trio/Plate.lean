module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Match

/-!
# Stable profiles ('plates'), their wire and projection
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

abbrev Wire (w) := c.G (c.wire w)

structure Plate where
  f : Profile c.T.K
  n : ℕ
  stable {g} (hg : g ∈ c.d.rung n) : f.right (1,g) = f

abbrev ride (p : Nat.Primes) (w v : NNReal) : Mor (c.Wire w) (c.Wire v) :=
  c.G.map (c.tape.rad p w v)

abbrev up := c.ride c.q
abbrev pShift := c.ride c.d.p

lemma ride_self (p) (w) : c.ride p w w = aid _ :=
  Eq.trans (congrArg c.G.toAF.map (show c.tape.rad p w w = aid _ from
    c.atlas.tapeValid.radT_self (c.uses p) w.2)) (c.G.map_aid _)

lemma ride_seq (p) {u v w} (hu : u ≤ v) (hv : v ≤ w) :
    c.ride p u v ≫ₐ c.ride p v w = c.ride p u w :=
  (c.G.map_seq ..).symm.trans (congrArg _ (show
    c.tape.rad p u v ≫ₐ c.tape.rad p v w = c.tape.rad p u w from
    c.atlas.tapeValid.radT_trans (c.uses p) u.2 hu hv))

section
variable [HaveTight]

lemma label : c.χ.label = some c.d.p := c.lvl.label_compactPt ..

abbrev genericLaw := c.tightLaws.generic (c.uses c.q)
abbrev residueLaw := c.tightLaws.residue (c.uses c.q) c.χ (by rw [c.label]; exact c.far)
abbrev readLaw z t := c.tightLaws.eval (c.uses c.q) c.far c.d.eval (t/c.rate z)

end

namespace Plate
variable {c} (P Q : c.Plate) {w : NNReal}

instance : LE c.Plate := ⟨fun p q => p.f ≤ q.f⟩

abbrev size := P.f.tightWidth
abbrev obj := c.Wire P.size

lemma size_le {P Q : c.Plate} (h : P ≤ Q) : P.size ≤ Q.size :=
  Profile.mass_le_mass h

abbrev kernel (w) := c.tape.kernel w P.f
abbrev jet (w) (x : c.S.pred X) := c.tape.jet w P.f x
abbrev projection (w) := c.tape.proj c.q w P.f
abbrev operator (s) := c.tape.endom c.q c.d.p P.f s

def proj (w) : c.Loop (c.Wire w) P.obj := c.loop (P.projection w)
abbrev cut := Q.proj P.size
def shift (s : ℝ) : c.Loop P.obj P.obj := c.loop (P.operator s)

variable [HaveTight]

lemma rank : c.A.W.rank P.obj = P.f.mass := by
  rw [c.rank_G]
  refine (c.tightLaws.mass _).trans ?_
  rw [c.atlas.mult,one_mul]

lemma rung_kernel (hw : P.size ≤ w) : (c.rung P.n).mem (P.kernel w) := by
  apply c.T.mem_atLevel.mpr
  intro g hg
  refine (c.tightLaws.act_kernel hw _).trans ?_
  rw [P.stable hg]

lemma ker_cover (hw : P.size ≤ w) : c.J.mem (P.kernel w) :=
  c.cover (P.rung_kernel hw)

lemma jet_cover (hw : P.size ≤ w) (x : c.S.pred X) : c.J.mem (P.jet w x) := by
  apply c.cover (n := P.n)
  apply c.T.mem_atLevel.mpr
  intro g hg
  refine (c.tightLaws.act_jet hw _ _).trans ?_
  rw [P.stable hg]

lemma rung_projection (hw : P.size ≤ w) : (c.rung P.n).mem (P.projection w) :=
  (c.rung P.n).pre _ (P.rung_kernel hw)

lemma rung_operator (s) : (c.rung P.n).mem (P.operator s) :=
  (c.rung P.n).map _ ((c.rung P.n).inf
    ((c.rung P.n).pre _ ((c.rung P.n).map _ (c.rung P.n).top))
    ((c.rung P.n).pre _ (P.rung_projection le_self_add)))

lemma tracks_proj (hw : P.size ≤ w) :
    c.Tracks (P.projection w) (P.proj w) :=
  c.tracks_loop (c.cover (P.rung_projection hw)) (c.residueLaw.proj_arrow hw)

lemma tracks_shift {s} (hs : 0 ≤ s) :
    c.Tracks (P.operator s) (P.shift s) :=
  c.tracks_loop (c.cover (P.rung_operator _)) (c.residueLaw.endom_arrow (c.uses _) _ hs)

lemma poly_proj (hw : P.size ≤ w) : c.Polynomial (P.proj w) :=
  (P.tracks_proj hw).poly (P.rung_projection hw)

lemma poly_shift {s} (hs : 0 ≤ s) : c.Polynomial (P.shift s) :=
  (P.tracks_shift hs).poly (P.rung_operator _)

lemma cancel (hw : P.size ≤ w) (z) : c.up P.size w ≫ₐ P.proj w z = aid _ :=
  (((c.tracks_graph _).seq (P.tracks_proj hw)).eq (c.tracks_graph _)
    (c.genericLaw.proj_cancel hw) z).trans (c.G.map_aid _)

lemma travel (hw : P.size ≤ w) {v} (hv : w ≤ v) (z) :
    c.up w v ≫ₐ P.proj v z = P.proj w z :=
  ((c.tracks_graph _).seq (P.tracks_proj (hw.trans hv))).eq (P.tracks_proj hw)
    (c.genericLaw.proj_travel hw hv) z

lemma cut_self (z) : P.cut P z = aid _ := by
  have e := P.cancel le_rfl z
  rw [up, c.ride_self, Mor.aid_seq] at e
  exact e

lemma cut_proj (hw : P.size ≤ w) (h : Q ≤ P) (z) :
    P.proj w z ≫ₐ P.cut Q z = Q.proj w z :=
  ((P.tracks_proj hw).seq (Q.tracks_proj (size_le h))).eq
    (Q.tracks_proj ((size_le h).trans hw)) (c.genericLaw.proj_rest hw h) z

lemma proj_shift (hw : P.size ≤ w) {s} (hs : 0 ≤ s) (z) :
    P.proj w z ≫ₐ P.shift s z = c.pShift w (w+s.toNNReal) ≫ₐ P.proj _ z :=
  ((P.tracks_proj hw).seq (P.tracks_shift hs)).eq
    ((c.tracks_graph _).seq (P.tracks_proj (hw.trans le_self_add)))
    (c.genericLaw.proj_endom (c.uses _) hw hs (by simp [hs])) z

lemma cut_shift (h : Q ≤ P) {s} (hs : 0 ≤ s) (z) :
    P.cut Q z ≫ₐ Q.shift s z = P.shift s z ≫ₐ P.cut Q z := by
  have e := congrArg (· ≫ₐ P.cut Q z) (P.proj_shift le_rfl hs z)
  change (P.cut P z ≫ₐ P.shift s z) ≫ₐ _ = _ at e
  rw [P.cut_self, Mor.aid_seq, Mor.seq_assoc, P.cut_proj Q le_self_add h] at e
  exact (Q.proj_shift (size_le h) hs z).trans e.symm

variable (z : c.Pt) {t : ℝ} (ht : 0 < t)

lemma ker_proj (hw : P.size ≤ w) :
    ((c.EV t).map (P.proj w z)).ker = c.sp z ht (P.kernel w) := by
  rw [← (P.tracks_proj hw).ker z ht]
  refine ((c.echo z ht (P.tracks_proj hw).cover).pre bip.inl).eq
    (c.echo z ht (P.ker_cover hw)) ?_
  change (c.read _).pre _ ((c.read _).sp (c.tape.proj c.q w P.f)) = _
  rw [(c.readLaw z t).proj_def hw, ← PP.pre_seq, bip.inl_desc, PP.pre_aid]

include ht

lemma shift_lower (a : Box (1/50)) (ha : P.f ≤ a.profile) {s} (hs : 0 ≤ s) :
    ((c.EV t).map (P.shift s z)).range ≤
      (tau (a.lowerDepth c.d.p s * c.rate z) _).range := by
  rw [← (P.tracks_shift hs).ran z ht]
  exact ((c.echo z ht (P.tracks_shift hs).cover).map bip.snd).le (c.echo_mark z ht _)
    ((c.tightLaws.depth (c.uses _) (c.uses _) c.travel _ _).lower a ha hs)

lemma shift_upper (a : Box (1/50)) (ha : P.f ≤ a.profile) {s} (hs : 0 ≤ s) :
    (tau (a.upperDepth c.d.p s * c.rate z) _).range ≤ ((c.EV t).map (P.shift s z)).range := by
  rw [← (P.tracks_shift hs).ran z ht]
  exact (c.echo_mark z ht _).le ((c.echo z ht (P.tracks_shift hs).cover).map bip.snd)
    ((c.tightLaws.depth (c.uses _) (c.uses _) c.travel _ _).upper a ha hs)

end Plate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
