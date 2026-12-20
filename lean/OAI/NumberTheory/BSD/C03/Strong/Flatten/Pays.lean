module
public import OAI.NumberTheory.BSD.C03.Strong.Flatten.Row
public import OAI.NumberTheory.BSD.C03.Transport.Weak
import OAI.NumberTheory.BSD.C09.Relax.Upper
import OAI.NumberTheory.BSD.C03.DetIneq

/-!
# Order of limits for prices

Any expense floor met by flat-array cuts (liminf) is met in the outer
sequence by the cuts transferred, generically, within rows.
Consequently recovery flattens back to outer recovery.

We do not need UI within the rows: `Row` suffices. Pull the cuts back,
then take their images along the two legs of the presenting span.
Within most rows the generic answer doesn't change. And the floor
is preserved in each step, by the determinant inequality for degrees.
Then use rowwise upper semicontinuity.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.AC.Transport

section

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC}
variable {X Y : ∀ i, (A i).Bundle} {f : ∀ i, X i ⟶ᵦ Y i}
variable {U : ∀ i, (X i).Cut} {V : ∀ i, (Y i).Cut} {t : ℝ}

private theorem pair (f : ∀ i, X i ⟶ᵦ Y i)
    (h : Degree.PaysPair u 1 (fun i => (X i).D) U 1 (fun i => (Y i).D) V t) :
    Degree.PaysPair u
      1 (fun i => (X i).D) (fun i => U i ⊓ (f i).fiber.comap (V i))
      1 (fun i => (Y i).D) (fun i => (f i).fiber.map (U i) ⊔ V i) t := by
  intro a ha
  filter_upwards [h a ha] with i hi
  obtain ⟨hu, hv, hb⟩ := hi
  change (X i).Good _ at hu
  change (Y i).Good _ at hv
  refine ⟨hu.inf (hv.comap _), (hu.map _).sup hv, hb.trans ?_⟩
  simp only [Pi.one_apply, one_mul]
  have aux {a b c d : ℝ} (h : a - b ≤ d - c) : a + c ≤ b + d := by
    have k := sub_le_iff_le_add'.mp h
    rwa [← add_sub_assoc, le_sub_iff_add_le] at k
  exact aux ((f i).det_ineq hu hv)

variable {B : AC} [∀ i, (A i).Tensor] [B.Tensor] {P : Transport u A B}

theorem Inverts.pays_map (h : P.Inverts f) (hu : Degree.Pays u 1 (fun i => (X i).D) U t) :
    Degree.Pays u 1 (fun i => (Y i).D) (fun i => (f i).fiber.map (U i)) t := by
  obtain ⟨x, l, m, r⟩ := h
  have k := l.upperLim.pays_right <| pair f (hu.add m.recover_bot.recovers.pays)
  rw [((l.fiber.rel_cut U).inf (r.fiber.comap m.recover_bot.rel)).eq] at k
  simpa using k

theorem Inverts.pays_comap (h : P.Inverts f) (hv : Degree.Pays u 1 (fun i => (Y i).D) V t) :
    Degree.Pays u 1 (fun i => (X i).D) (fun i => (f i).fiber.comap (V i)) t := by
  obtain ⟨x, l, m, r⟩ := h
  have k := m.upperLim.pays_right (pair f (l.recover_top.recovers.pays.add hv)).swap
  rw [((r.fiber.map l.recover_top.rel).sup (m.fiber.rel_cut V)).eq] at k
  simpa using k

end

namespace Flatten

variable {ι : Type} {κ : ι → Type} {u : Ultrafilter ι} {v : ∀ i, Ultrafilter (κ i)}
variable {A : Sigma κ → AC} {B : ι → AC} {C : AC}
variable [∀ k, (A k).Tensor] [∀ i, (B i).Tensor] [C.Tensor]
variable {P : Transport u B C}
variable {Q : ∀ i, Transport (v i) (fun j => A ⟨i, j⟩) (B i)}
variable {R : Transport (uSum u v) A C}
variable {f : P.Flatten Q R}
variable {X : ∀ k, (A k).Bundle} {Y : ∀ i, (B i).Bundle} {x : C.Bundle}
variable {g : ∀ i, (Q i).G.Link (fun j => (X ⟨i,j⟩).fiber) (Y i).fiber}
variable {U : ∀ k, (X k).Cut} {V : ∀ i, (Y i).Cut} {t : ℝ}

theorem pays_genuine (l : ∀ i, (Q i).Link (fun j => X ⟨i,j⟩) (Y i))
    (hv : ∀ᶠ i in (u : Filter ι), (l i).fiber.relCut (fun j => U ⟨i,j⟩) (V i))
    (h : Degree.Pays (uSum u v) 1 (fun k => (X k).D) U t) :
    Degree.Pays u 1 (fun i => (Y i).D) V t := by
  intro s hs
  filter_upwards [hv, eventually_uSum.mp (h s hs)] with i hi hk
  simp only [Pi.one_apply, one_mul] at hk ⊢
  rw [← hi.eq]
  exact (l i).upper _ _ fun _ ha => hk.mono fun _ hj => ⟨hj.1, ha.le.trans hj.2⟩

namespace Row
variable (h : f.Row X Y g)

include h

theorem pays (hv : ∀ᶠ i in (u : Filter ι), (g i).relCut (fun j => U ⟨i,j⟩) (V i))
    (hp : Degree.Pays (uSum u v) 1 (fun k => (X k).D) U t) :
    Degree.Pays u 1 (fun i => (Y i).D) V t := by
  obtain ⟨w⟩ := h
  refine pays_genuine w.t ?_ (w.invQ.pays_map (w.invP.pays_comap hp))
  filter_upwards [hv, w.pRows, w.qRows] with i hi hp hq
  simpa using hq.map (hp.comap hi)

theorem pays_cut (hp : Degree.Pays (uSum u v) 1 (fun k => (X k).D) U t) :
    Degree.Pays u 1 (fun i => (Y i).D) (fun i => (g i).cut fun j => U ⟨i,j⟩) t :=
  h.pays (.of_forall fun i => (g i).rel_cut _) hp

variable (b : P.Link Y x)

theorem link_cut (U : ∀ k, (X k).Cut) :
    (h.link b).fiber.cut U =
      b.fiber.cut (fun i => (g i).cut (fun j => U ⟨i,j⟩)) :=
  f.G.link_cut _ _ U

variable {s : x.Cut}

theorem relCut_iff (hv : ∀ᶠ i in (u : Filter ι), (g i).relCut (fun j => U ⟨i,j⟩) (V i)) :
    (h.link b).fiber.relCut U s ↔ b.fiber.relCut V s := by
  rw [Stage.Transport.Link.relCut, Stage.Transport.Link.relCut, h.link_cut,
    (P.limit.rankCompat b.fiber).lim_congr (hv.mono fun _ hi => hi.eq)]

theorem recovers (hv : ∀ᶠ i in (u : Filter ι), (g i).relCut (fun j => U ⟨i,j⟩) (V i))
    (hu : (h.link b).fiber.relCut U s)
    (hp : Degree.Recovers (uSum u v) 1 (fun k => (X k).D) x.D U s) :
    Degree.Recovers u 1 (fun i => (Y i).D) x.D V s := by
  obtain rfl := ((h.relCut_iff b hv).mp hu).eq
  exact b.upperLim.rec_of_pays (h.pays hv hp.pays)

theorem recovers_cut (hu : (h.link b).Recover U s) :
    Degree.Recovers u 1 (fun i => (Y i).D) x.D
      (fun i => (g i).cut (fun j => U ⟨i,j⟩)) s :=
  h.recovers b (.of_forall fun i => (g i).rel_cut _) hu.rel hu.recovers

theorem recover_outer_eventually
    (hv : ∀ᶠ i in (u : Filter ι), (g i).relCut (fun j => U ⟨i,j⟩) (V i))
    (hu : (h.link b).Recover U s) :
    b.fiber.relCut V s ∧ x.Good s ∧
      (∀ᶠ i in (u : Filter ι), (Y i).Good (V i)) ∧
      Tendsto (fun i => (Y i).price (V i)) u (𝓝 (x.price s)) := by
  have k := h.recovers b hv hu.rel hu.recovers
  exact ⟨(h.relCut_iff b hv).mp hu.rel, k.reg, k.eventually_reg,
    by simpa only [Pi.one_apply, one_mul] using! k.tendsto⟩

end Row
end Flatten
end OAI.NumberTheory.BSD.AC.Transport
