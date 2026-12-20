module
public import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Plug
public import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Peel
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.LeafService

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet C09 Weaver

/-- Packaged inputs. -/
structure Hut (W : Coh) [W.Core] (G : QGroup) (a : ℕ) where
  R : Rotor W G
  L : Weaver W G
  S : Sky G a
  [law : R.Law]
  [tapes : R.HasTapes]
  [masked : L.Masked]
  [basic : S.Basic]
  link : L.Link R S
  short : Cloth.Shortening L S

namespace Hut

attribute [instance] law tapes masked basic

def toll (x : NW) (p : Pulse) := x.n * (x.indPacket p).comass

lemma toll_nonneg (x p) : 0 ≤ toll x p :=
  mul_nonneg (Nat.cast_nonneg _) (Packet.comass_nonneg _)

lemma toll_zero (x) : toll x 0 = 0 := by simp [toll]

lemma toll_rt {G : QGroup} (x) (p : Pulse) (z : Z G) :
    toll x (p.rt z) = z.R * toll x p := by
  rw [toll, toll, NW.indPacket_rt, Packet.comass_rt, mul_left_comm]

def rate : Fees where
  sprFee q x := x.n * (x.sprPacket q).comass
  indFee s x := toll x (s.val x)
  sprFee_zero := by funext; simp
  indFee_zero := by funext x; exact toll_zero x
  sprFee_nonneg q x := mul_nonneg (Nat.cast_nonneg _) (Packet.comass_nonneg _)
  indFee_nonneg s x := toll_nonneg ..

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable (h : Hut W G a) {I : Type} [Fintype I] (x : NW) (t : I ↪ ℕ) (A : Atom I)

instance : h.L.Ready := h.link.ready
instance : h.L.Shaded := h.link.shaded

/-- Leaf system. -/
def c : h.L.Cloth (A.Leaf x.n) where
  color := {
    toFun
      | .inl (.inl i, k) => Foliage.color (.anc (t i)) k
      | .inl (.inr j, k) => Foliage.color (.spr (A.tint j)) k
      | .inr k => Foliage.color (.ind (A.ink k)) 0
    inj' := by
      rintro (⟨(_|_),_⟩|_) (⟨(_|_),_⟩|_) e <;>
        simpa [Fin.ext_iff] using Foliage.color_inj e
  }
  width
    | .inl (.inl _, _) => 1
    | .inl (.inr j, _) => rate.sprWidth A.spr j x
    | .inr k => rate.indWidth (A.ind k) x

/-- Full exit prefixes. -/
def front {I : Type} (x : NW) (A : Atom I) : A.Leaf x.n → Portion
  | .inl _ => initial 1
  | .inr k => initial (A.ind k).h

def q (p : I → Pulse) :=
  (h.c x t A).qsec (front x A) ((A.leafEdges x).profile G) (fins G (A.probe x p))

def germ :=
  W.nCut ((h.c x t A).canopy (front x A)).widen (h.q x t A 0)

def ochre (k : ℕ) := Foliage.color (.ind k) 0

def passive (k l : ℕ) (b b' : ℝ) (p : Packet) :=
  let u := h.L.tape (ochre k) b
  let v := h.L.tape (ochre l) b'
  W.nCut (u.obj * v.obj) (u.diag v (p.profile G))

@[instance_reducible] def room : Room W G a where
  Φ := h.R.action
  sky := h.S
  pos := h.S.pos
  extra := Foliage.extra
  fees := rate
  toll := toll
  plug := Foliage.plug h.L a
  retag x c d p := Foliage.go h.L a x c d p p
  exit x c := Foliage.go h.L a x c c
  atom := h.germ
  passive _ := h.passive
  query := h.q

abbrev kit := h.room.kit x

instance : (h.room.kit x).PlugLaw where
  plug_apart := Foliage.apart h.L a x _ _ _ _
  plug_apart_extra := Foliage.apart_extra h.L a x
  retag_on c d p := Foliage.go_on h.L a x c d p p
  retag_self c := Foliage.go_self h.L a x c
  retag_comp c d e p := Foliage.go_comp h.L a x c d e (.refl p) (.refl p)
  exit_on c := Foliage.go_on h.L a x c c
  exit_self c := Foliage.go_self h.L a x c
  exit_epi c := Foliage.go_epi h.L a x c c
  exit_comp c := Foliage.go_comp h.L a x c c c
  retag_exit c d := Foliage.go_natural h.L a x c d
  rk_plug_anc c := Foliage.rk_anc h.L a x c
  rk_plug_spr_le c := Foliage.rk_spr_le h.L a x c
  rk_plug_spr c := Foliage.rk_spr h.L a x c
  rk_plug_ind_le c := Foliage.rk_ind_le h.L a x c
  rk_plug_ind c := Foliage.rk_ind h.L a x c

lemma passive_window (k b) : (h.kit x).passiveWindow k b = h.L.port (ochre k) b := by
  refine (Foliage.plug_ind h.L a x (.ind k) (fun _ => b) 0 b).trans ?_
  exact h.L.pane_full _ _ _ (by simp [Portion.size])

lemma due (p : I → Pulse) :
    h.room.due x p = ∑ i, (A.probe x p i).mass := by
  change ∑ i, x.n * (x.indPacket (p i)).comass = _
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Atom.probe]

lemma width_paid (p : I → Pulse) :
    (h.c x t A).width = A.leafWidths x p + paid (A.leafEdges x) (A.probe x p) := by
  funext z
  rw [paid, Atom.leafEdges, Edges.fee_add]
  rcases z with (⟨(i|j),k⟩|k)
  · simp [c, Atom.leafWidths, Edges.fee_block_inl]
  · simp [c, Atom.leafWidths, Atom.probe, Edges.fee_eq_comass,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Atom.waves,
      Fees.sprWidth, rate]
  · simp [c, Atom.leafWidths, Atom.eff, Atom.probe, Edges.fee_eq_comass,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Atom.waves,
      Fees.indWidth, rate, toll]
    rw [← add_assoc, sub_add_cancel]

lemma width_net :
    (h.c x t A).width - (A.leafEdges x).fee = A.leafWidths x 0 := by
  rw [h.width_paid x t A 0, paid]
  funext i
  simp

def stem {I : Type} (x : NW) (A : Atom I) : I × Fin x.n ↪ A.Leaf x.n where
  toFun z := .inl (.inl z.1, z.2)
  inj' := by rintro ⟨_,_⟩ ⟨_,_⟩ e; cases e; rfl

lemma covers : (h.c x t A).Covers (front x A) (A.leafEdges x) (stem x A) where
  wide _ := by simp [c, front, stem, size_initial zero_le_one]
  le := by
    rintro (⟨(i|j),k⟩|k)
    · simp [c, front, size_initial zero_le_one]
      exact Finset.sum_nonneg fun _ _ => Packet.comass_nonneg _
    · simp [c, front, stem, size_initial zero_le_one, Atom.leafEdges,
        Fintype.sum_prod_type, Atom.waves, Fees.sprWidth, rate]
    · simp [c, front, stem, size_initial ((A.ind k).nonneg.trans (A.ind k).fits),
        Atom.leafEdges, Fintype.sum_prod_type, Atom.waves, Fees.indWidth, rate, toll,
        (A.ind k).fits]

lemma loss : (h.c x t A).loss (front x A) (A.leafEdges x) = 0 :=
  (h.c x t A).loss_zero _ _ h.short (h.covers x t A)

open OAI.NumberTheory.HeckeWeil.AR

def asked (p : I → Pulse) :=
  (h.c x t A).fieldCut ((A.leafEdges x).profile G) (fins G (A.probe x p))

lemma asked_zero : h.asked x t A 0 = (h.c x t A).sec ((A.leafEdges x).profile G) := by
  simp [asked]

lemma asked_le (p) : h.asked x t A p ≤ h.asked x t A 0 := by
  rw [h.asked_zero]
  exact inf_le_left

lemma loss_asked (p) :
    ((h.c x t A).out (front x A)).dropLen (h.asked x t A p) = 0 :=
  Arr.dropLen_of_le (h.loss x t A) inf_le_left

lemma len_asked (p) :
    len (h.asked x t A p) = h.S.v (A.leafEdges x) (A.leafWidths x p) := by
  rw [asked, (h.c x t A).len_field h.link ((A.leafEdges x).profile_lsc G),
    h.width_paid x t A p]
  exact h.S.irisLen_paid ..

lemma q_map (p) :
    h.q x t A p = ((h.c x t A).out (front x A)).map (h.asked x t A p) := rfl

lemma q_clear : W.Clear ((h.c x t A).canopy (front x A)).widen (h.q x t A 0) := by
  rw [q, Atom.probe_zero, fins_zero]
  exact (h.c x t A).qsec_clear ..

lemma atom : W.νη.cut ((h.kit x).atom t A) = h.q x t A 0 :=
  (h.q_clear x t A).νη_nCut

lemma len_q (p) : len (h.q x t A p) = len (h.asked x t A p) := by
  rw [h.q_map, Arr.len_map_drop, h.loss_asked, sub_zero]
  rw [((h.c x t A).out_on ..).src]
  exact (h.c x t A).field_le ..

lemma cap_asked [W.Scaled] [C08.StarTheory.{0}] (p) (u : ℝ) :
    W.cap (h.c x t A).obj (h.asked x t A p) (u + h.room.due x p) =
      h.S.v ((A.leafEdges x).aug (A.probe x p)) (vaug (A.leafWidths x p) u) := by
  rw [asked, (h.c x t A).cap_field h.link ((A.leafEdges x).profile_lsc G),
    h.width_paid x t A p, h.due x A]
  · exact h.S.iris_paid ..
  · exact fun _ => Packet.lsc_profile _ _

end Hut
end OAI.NumberTheory.BSD.RADCOM.C10
