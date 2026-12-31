module

public import OAI.NumberTheory.Langlands.BlochKato.Gauge.Reads.GaugeTop

/-!
# Splicing and reading an indicator

Take models M ≤ N in a gauge. Though they need not fit between actual
scalar bounds in the gauge unit, they do fit after projecting to its
room. Hence specialization cost M → M.spec N x is precisely the J gain
on indicator x. To see this, first take a wide enough scalar window,
then in the model lattice enclose both it and [M,N] in a common window,
and compare by clipping.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Gauge.Reads

open Section Fam Fam.Model

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [F.Sound] [OrdinaryAPI] [Scope.RoomAPI]
  {g : Gauge F} (hg : g.Reads)

local notation "pt" => g.scope.pt

include hg

lemma pt_mono : Monotone pt :=
  fun _ _ => hg.valid.pt_mono trivial trivial

lemma pt_sup (M N) : pt (M ⊔ N) = pt M ⊔ pt N :=
  hg.valid.fm.pt_sup trivial trivial

lemma pt_inf (M N) : pt (M ⊓ N) = pt M ⊓ pt N :=
  hg.valid.fm.pt_inf trivial trivial

lemma rk_pt (M) : rk (pt M) = g.ht M :=
  hg.valid.fm.rk_pt trivial

variable {M N P Q : F.Model}

/-- Clipping needs only room-level bounds between the windows. -/
lemma pt_spec_clip (hp : P ≤ Q) (h : M ≤ N) (hl : pt P ≤ pt M) (hu : pt N ≤ pt Q) (x) :
    pt (M.spec N x) = pt M ⊔ (pt (P.spec Q x) ⊓ pt N) := by
  let W := (P ⊓ M).spec (Q ⊔ N) x
  have h₁ : M ⊔ (W ⊓ N) = M.spec N x := spec_clip inf_le_right h le_sup_right
  have h₂ : P ⊔ (W ⊓ Q) = P.spec Q x := spec_clip inf_le_left hp le_sup_left
  rw [← h₁, ← h₂, hg.pt_sup, hg.pt_inf, hg.pt_sup, hg.pt_inf,
    sup_inf_assoc_of_le _ (hl.trans (hg.pt_mono h)), ← sup_assoc,
    sup_eq_left.mpr hl, inf_assoc, inf_eq_right.mpr hu]

lemma window (h : M ≤ N) :
    ∃ a b : ℝ, a ≤ b ∧ pt (g.scope.base a) ≤ pt M ∧ pt N ≤ pt (g.scope.base b) := by
  obtain ⟨a,_,ha,-⟩ := hg.valid.bounded (u := M) trivial
  obtain ⟨_,b,-,hb⟩ := hg.valid.bounded (u := N) trivial
  rw [← hg.valid.pt_le_iff trivial trivial] at ha hb
  refine ⟨a,b,?_,ha,hb⟩
  have hr (t) : rk (pt (g.scope.base t)) = t :=
    (hg.valid.fm.rk_pt trivial).trans (hg.valid.height_base t)
  exact (hr a).symm.trans_le ((rk_mono (ha.trans ((hg.pt_mono h).trans hb))).trans_eq (hr b))

lemma J_spec [Scope.SunAPI] (h : M ≤ N) {x} (hx : F.Actual x) :
    g.J x N - g.J x M = g.ht (M.spec N x) - g.ht M := by
  obtain ⟨a,b,hab,ha,hb⟩ := hg.window h
  have hs : pt (M.spec N x) =
      pt M ⊔ (pt (g.scope.strip a b x) ⊓ pt N) :=
    hg.pt_spec_clip (twist_mono (smul_le_smul_of_nonneg_right hab hg.nonneg) _) h ha hb x
  rw [hg.valid.fm.pt_base] at ha hb
  have hn := hg.pt_mono h
  rw [J, J, hg.valid.sf.J_ind hx (ha.trans hn) hb, hg.valid.sf.J_ind hx ha (hn.trans hb),
    ← hg.rk_pt, ← hg.rk_pt, hs, inf_comm _ (pt N)]
  have e := rk_sup_add_rk_inf (pt M) (pt N ⊓ pt (g.scope.strip a b x))
  rw [← inf_assoc, inf_eq_left.mpr hn] at e
  linarith only [e]

lemma J_mono [Scope.SunAPI] {x} (hx : F.Actual x) :
    Monotone (g.J x) :=
  fun _ _ h => sub_nonneg.mp ((hg.J_spec h hx).symm ▸
    sub_nonneg.mpr (hg.mono (le_spec ..)))

end OAI.NumberTheory.Langlands.BlochKato.Gauge.Reads
