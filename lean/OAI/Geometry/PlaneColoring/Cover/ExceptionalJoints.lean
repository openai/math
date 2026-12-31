module

public import OAI.Geometry.PlaneColoring.Cover.FourfoldSplitting
public import OAI.Geometry.PlaneColoring.Cover.TieSignatures

/-!
# Joints and the exceptional locus

Pairs of points, with a common live pair at unit distance. Away from crowns, we call
such a pair exceptional if one point has multiplicity four, or the points can be
approximated by strictly near occurrences of one color of the live pair.
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable (H : Cover)

structure Joint (p : Palette) (x y : ℂ) : Prop where
  pair : p.card = 2
  unit : dist x y = 1
  left : H.Live x p
  right : H.Live y p

def closeIn (p : Palette) : Set (ℂ × ℂ) :=
  {z | ∃ a ∈ p, z.1 ∈ H a ∧ z.2 ∈ H a ∧ dist z.1 z.2 < 1}

structure Exceptional (p : Palette) (x y : ℂ) : Prop extends H.Joint p x y where
  noLeft : ¬H.Crown x
  noRight : ¬H.Crown y
  reason : 4 ≤ (H.M x).card ∨ 4 ≤ (H.M y).card ∨ (x,y) ∈ closure (H.closeIn p)

variable {H} {x y z : ℂ} {p q : Palette} {a b : Color}

theorem Joint.symm (j : H.Joint p x y) : H.Joint p y x :=
  ⟨j.pair, (dist_comm ..).trans j.unit, j.right, j.left⟩

theorem Joint.three (j : H.Joint p x y) : 3 ≤ (H.M x).card := by
  have h := Finset.card_lt_card ⟨j.left.subset, j.right.2 x j.symm.unit⟩
  rwa [j.pair] at h

theorem Exceptional.symm (j : H.Exceptional p x y) : H.Exceptional p y x := by
  refine ⟨j.toJoint.symm, j.noRight, j.noLeft, ?_⟩
  rcases j.reason with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · have m : MapsTo Prod.swap (H.closeIn p) (H.closeIn p) := by
      rintro _ ⟨a,ha,hx,hy,d⟩
      exact ⟨a,ha,hy,hx,(dist_comm ..).trans_lt d⟩
    exact .inr (.inr (m.closure continuous_swap h))

variable (H) [H.Good] [H.HasParity] [H.Knots]

private theorem closed_joint_end : IsClosed {x | 3 ≤ (H.M x).card ∧ ¬H.Crown x} := by
  refine isClosed_iff_frequently.mpr fun x f =>
    ⟨isClosed_iff_frequently.mp (H.isClosed_card_M 3) x (f.mono fun _ h => h.1), fun hc => ?_⟩
  obtain ⟨y,⟨hy,hn⟩,h⟩ :=
    (f.and_eventually (eventually_nhdsWithin_iff.mp hc.isD.punctured_two)).exists
  have := hy.trans (h (show y ≠ x from fun e => hn (e.symm ▸ hc)))
  contradiction

theorem isClosed_exceptional (p) : IsClosed {t : ℂ × ℂ | H.Exceptional p t.1 t.2} := by
  let X := {x | 3 ≤ (H.M x).card ∧ ¬H.Crown x} ∩ {x | H.Live x p}
  have hc : IsClosed X := H.closed_joint_end.inter (H.isClosed_live _)
  suffices {t : ℂ × ℂ | H.Exceptional p t.1 t.2} =
      ({_t | p.card = 2} ∩ {t | dist t.1 t.2 = 1} ∩ (X ×ˢ X)) ∩
      ({t | 4 ≤ (H.M t.1).card} ∪ ({t | 4 ≤ (H.M t.2).card} ∪ closure (H.closeIn p))) by
    rw [this]
    exact ((isClosed_const.inter (isClosed_eq (continuous_fst.dist continuous_snd)
      continuous_const)).inter (hc.prod hc)).inter
      (((H.isClosed_card_M 4).preimage continuous_fst).union
        (((H.isClosed_card_M 4).preimage continuous_snd).union isClosed_closure))
  ext t
  constructor
  · intro (h : H.Exceptional ..)
    exact ⟨⟨⟨h.pair,h.unit⟩, ⟨⟨h.three,h.noLeft⟩,h.left⟩, ⟨h.symm.three,h.noRight⟩,h.right⟩,
      h.reason⟩
  · rintro ⟨⟨⟨hc,d⟩, ⟨⟨-,nx⟩,hx⟩, ⟨-,ny⟩,hy⟩,r⟩
    exact ⟨⟨hc,d,hx,hy⟩, nx,ny,r⟩

theorem closed_exists_unit_pair (R : ℂ → ℂ → Prop)
    (hc : IsClosed {t : ℂ × ℂ | R t.1 t.2})
    (h : ∀ x y, R x y → dist x y = 1) : IsClosed {x | ∃ y, R x y} := by
  let S := Metric.sphere (0 : ℂ) 1
  let T := {w : ℂ × S | R w.1 (w.1 + w.2)}
  have hT : IsClosed T := hc.preimage (continuous_fst.prodMk
    (continuous_fst.add (continuous_subtype_val.comp continuous_snd)))
  have eq : {x | ∃ y, R x y} = Prod.fst '' T := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      have hv : y - x ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, ← dist_eq_norm, dist_comm]
        exact h _ _ hy
      exact ⟨(x,⟨_,hv⟩), show R x (x + (y-x)) by simpa using hy, rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨_,hw⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ hT

theorem closed_exceptional_ends (p) : IsClosed {x | ∃ y, H.Exceptional p x y} :=
  closed_exists_unit_pair _ (H.isClosed_exceptional p) fun _ _ j => j.unit

variable {H} [H.ResidualPaletteSeparation]

theorem Exceptional.hits (j : H.Exceptional {a,b} x y) (h : H.Blocker x q) :
    a ∈ q ∨ b ∈ q := by
  by_contra! n
  have hh := h.two_more
  rw [h.card] at hh
  have s := h.split ((H.card_le_four _).antisymm hh)
  have eq := Finset.eq_of_subset_of_card_le (Finset.subset_sdiff.mpr
      ⟨j.left.subset, by simp [n]⟩)
    (s.cardK.le.trans j.pair.ge)
  exact s.no_joint j.noLeft j.unit (H.card_le_four _) (eq ▸ j.right)

theorem Joint.triple (j : H.Joint p x y) (hc : q.card = 3) (hx : H.Live x q) :
    ¬ H.Live y q :=
  no_joint_three j.unit (H.card_le_four _) (H.card_le_four _) hc hx

end OAI.Geometry.PlaneColoring.Cover
