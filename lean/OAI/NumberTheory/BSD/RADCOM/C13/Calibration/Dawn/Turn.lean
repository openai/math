module
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Basic
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Matches
import OAI.NumberTheory.BSD.RADCOM.C07.E.Slot
import OAI.NumberTheory.BSD.RADCOM.C07.A.NetBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

/-!
# Turning a paired label by deck translation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn

open Sheet CategoryTheory AG.Space Cones

namespace Bank

variable (b : Bank)

abbrev YObj (a) := b.v.q.gS a b.B b.w
abbrev O (d) := b.W.η.ob (b.W.horiz b.T.E d)
abbrev Shift := pt KB ⟶ b.T.E.world
abbrev Λ := b.T.E.dyadic
abbrev jet (d) := b.W.hdy b.T.E .E d
abbrev deck (t : b.Shift) (d) := b.W.η.arr (b.W.deck b.T.E d t)
abbrev net (a d) := (b.v.loom a d).net b.B b.w

structure Turn (t : b.Shift) (j : ℕ) (Δ : b.Λ) : Prop where
  tor : IsOfFinAddOrder t
  color : OAI.NumberTheory.BSD.RADCOM.color j = .E
  jet {d : HMat ℕ} (hd : d.DP {j}) (g : b.Λ) (h) :
    (b.deck t d).map (b.jet d j g h) = b.jet d j (g + Δ) h

theorem turn [Coh.HJetAPI] {j : ℕ} (hc : color j = .E) (Δ : b.Λ) :
    ∃ t, b.Turn t j Δ := by
  have tor (g : b.Λ) : IsOfFinAddOrder g.val := b.T.E.dyadic_le_tors g.property
  obtain ⟨t,ht,e⟩ := b.T.E.exists_unitRow_torsion (a := .E) (-Δ).val hc (tor (-Δ))
  refine ⟨t, ht, hc, fun hd g h => ?_⟩
  rw [← sub_neg_eq_add]
  exact b.W.deck_hjet b.T.E hd (Finset.mem_singleton_self j) hc ht (tor g) e h

lemma deck_on (t : b.Shift) (d) : b.deck t d :ₒ b.O d ⟶ b.O d := by
  unfold deck O
  wt

lemma hi (a d) : (b.net a d).hi = (b.YObj a).full * (b.O d).full := by
  rw [← Ob.full_mul]
  unfold YObj PacketRF.gS O
  rw [← Map.ob_mulT]
  rfl

lemma z_eq (a d j g h) : (b.net a d).z j g h = (b.YObj a).full * b.jet d j g h := rfl


private lemma box_cyl {a : HMat ℕ} (ha : a.DP b.y) (B : Box) :
    ∃ U ≤ (b.YObj a).full, ∀ d, (b.net a d).box B = U * (b.O d).full := by
  let f := b.W.η.arr ((b.v.q.rf a).res b.B B b.w)
  have : f.src = b.YObj a := by
    have res : ((b.v.q.rf a).res b.B B b.w).src = b.v.q.S a b.B b.w :=
      ((b.masks.phase ha).rf.valid.res ..).src
    unfold f YObj PacketRF.gS
    wt
  exact ⟨f.ker, this ▸ f.ker_le_full, fun _ => rfl⟩

private lemma y_cyl {a : HMat ℕ} (ha : a.DP b.y) {i} (hi : i ∈ b.y) (g h) :
    ∃ U ≤ (b.YObj a).full, ∀ d, (b.net a d).y i g h = U * (b.O d).full :=
  ⟨b.v.q.axes a i b.B b.w g h,
    b.valid.full.le ha.wallPD.valid (.axis hi) b.B b.w g h, fun _ => rfl⟩


/-- The induced cut map: tensor with spectator, after turning. -/
def swing (t : b.Shift) (a d c : HMat ℕ) (X : b.W.G.Cut) : b.W.G.Cut :=
  ((b.YObj a).id * b.deck t d * (b.O c).id).map (X * (b.O c).full)

lemma swing_mono (t a d c) : Monotone (b.swing t a d c) :=
  fun _ _ h => Arr.map_mono _ (mul_le_mul' h le_rfl)

lemma swing_sup (t a d c X Y) :
    b.swing t a d c (X ⊔ Y) = b.swing t a d c X ⊔ b.swing t a d c Y := by
  unfold swing
  rw [Cut.sup_mul_cut, Arr.map_sup]

lemma swing_mul (t a d c) {U V : b.W.G.Cut}
    (hu : U ≤ (b.YObj a).full) (hv : V ≤ (b.O d).full) :
    b.swing t a d c (U * V) = U * ((b.deck t d).map V * (b.O c).full) := by
  have hv' : V ≤ (b.deck t d).src.full := (b.deck_on t d).src.symm ▸ hv
  unfold swing
  rw [Arr.map_mul_id _ le_rfl, Arr.map_id_mul hu hv', mul_assoc]
  rw [Arr.src_mul, Ob.src_id, Ob.full_mul]
  exact mul_le_mul' hu hv'

namespace Turn

variable [Coh.MarkerAPI] {b} {i j : ℕ} {t : b.Shift} {Δ : b.Λ} {S : Finset ℕ}
    {a d c : HMat ℕ}
    (turn : b.Turn t j Δ)
    (hd : d.DP {j}) (hc : c.DP S) (dis : Disjoint ({j} : Finset ℕ) S)
include turn hd hc dis


lemma cyl {U} (hu : U ≤ (b.YObj a).full) :
    b.swing t a d c (U * (b.O d).full) = U * (b.O (d+c)).full := by
  have split : b.O (d+c) = b.O d * b.O c := by
    unfold O
    rw [b.W.horiz_add b.T.E hd.toPD hc.toPD dis, Map.ob_mulT]
  have epi := (b.W.η.iso_arrT (b.W.deck_iso _ hd.toPD turn.tor)).epi
  change (b.deck t d).Epi at epi
  rw [b.swing_mul _ _ _ _ hu le_rfl, Arr.map_full (b.deck_on t d).src, epi.im,
    (b.deck_on t d).tgt, split, Ob.full_mul]

lemma hi : b.swing t a d c (b.net a d).hi = (b.net a (d+c)).hi := by
  rw [Bank.hi, Bank.hi, turn.cyl hd hc dis le_rfl]

lemma profile (ha : a.DP b.y) (h) :
    b.swing t a d c ((b.v.phase a).slotKer b.B b.w h * (b.O d).full) =
      (b.v.phase a).slotKer b.B b.w h * (b.O (d+c)).full :=
  turn.cyl hd hc dis ((b.masks.phase ha).slotKer_le ..)

variable (ha : a.DP b.y) (hi : i ∈ b.y)

include ha in
lemma box (B) : b.swing t a d c ((b.net a d).box B) = (b.net a (d+c)).box B := by
  obtain ⟨_,hu,h⟩ := b.box_cyl ha B
  rw [h,h,turn.cyl hd hc dis hu]


include ha hi in
lemma y (g h) : b.swing t a d c ((b.net a d).y i g h) = (b.net a (d+c)).y i g h := by
  obtain ⟨_,hu,k⟩ := b.y_cyl ha hi g h
  rw [k,k,turn.cyl hd hc dis hu]

variable [Coh.HJetAPI]

omit [Coh.MarkerAPI] in
lemma z (g : b.Λ) (h) :
    b.swing t a d c ((b.net a d).z j g h) = (b.net a (d+c)).z j (g+Δ) h := by
  have hj := Finset.mem_singleton_self j
  have hv : b.jet d j g h ≤ (b.O d).full := b.W.hjet_le _ hd hj turn.color _ _
  rw [z_eq, z_eq, b.swing_mul _ _ _ _ le_rfl hv, turn.jet hd]
  congr 1
  exact (b.W.hjet_add_left _ hd hc dis hj turn.color _ _).symm

include ha hi

variable (p : Pairing b.Λ) (mate : p.j i = j) (off : ∀ g, p.tag i g = g + Δ)
include mate off

lemma rect (r) :
    b.swing t a d c ((b.net a d).rect (.one i j) {i} r) =
      (b.net a (d+c)).rect p {i} r := by
  unfold Net.rect
  simp only [fjoin_singleton, Pairing.tag_one, Pairing.j_one]
  rw [b.swing_sup, b.swing_sup, turn.y hd hc dis ha hi, turn.box hd hc dis ha,
    turn.z hd hc dis, mate, off]


lemma cone (hp : i ∈ p.s) :
    b.swing t a d c ((b.net a d).cone b.B (.one i j) (.const {i} b.e b.L)) ≤
      (b.net a (d+c)).cone b.B p (.const p.s b.e b.L) := by
  refine le_csInf (Set.insert_nonempty ..) ?_
  rintro _ (rfl | ⟨r,⟨hr,allow⟩,rfl⟩)
  · refine (b.swing_mono _ _ _ _ ?_).trans_eq (turn.hi hd hc dis)
    exact csInf_le (OrderBot.bddBelow _) (Set.mem_insert ..)
  · have hs := Finset.singleton_subset_iff.mpr hp
    refine le_trans ?_ (Net.rect_subset hs)
    rw [← turn.rect hd hc dis ha hi p mate off]
    refine b.swing_mono _ _ _ _ (csInf_le (OrderBot.bddBelow _) ?_)
    exact Or.inr ⟨r,⟨hr.mono hs, fun v hv => (hr.cost_subset hs _).trans (allow v hv)⟩,rfl⟩

end Turn
end Bank
end OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn
