module
public import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.MPass
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.FubiniOn
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.FubiniLimit
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.DepChoice

/-!
# Inner profiles under flat UI

Flat UI both forces UI on the row limits and kills the two
escapes in the outer limit. On rows with ordinary UI a.e.,
flat UI iff row limits have outer UI.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit.FlattenProof
open Sheet Filter Topology
universe u v w

variable [UPTheory]
variable {ι : Type u} {κ : ι → Type v} {Ω : Type w}
  [∀ i, Small.{1} (κ i)]
  {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
  {W : Ω → Coh} {X : ι → Coh} {Y : Coh}
  {K : ∀ i, Limit (V i) (fun j => W (z i j)) (X i)}
  {A : ∀ ω, (W ω).C.Ob} {B : ∀ i, (X i).C.Ob}
  {l : ∀ i, (K i).g.UPLink}

local notation "F" => fubiniOn U V z

variable (U A l B) in
def Rows : Prop :=
  ∀ᶠ i in U, (K i).MPass (fun j => A (z i j)) (l i) (B i)


namespace Rows

theorem eta (h : Rows U A B l) :
    ∀ᶠ i in U, (X i).η.ob (B i) = (l i).tgt :=
  Filter.Eventually.mono h fun _ hi => hi.eta

theorem eta_src (h : Rows U A B l) :
    ∀ᶠ i in U, ∀ᶠ j in V i, (W (z i j)).η.ob (A (z i j)) = (l i).src j := by
  apply Filter.Eventually.mono h
  rintro i ⟨a,eq,eg,-⟩
  rw [← eg]
  filter_upwards [a.eta,eq] with j e f using f ▸ e

theorem adm_of_pass (hp : ∀ᶠ i in U, (K i).Pass (fun j => A (z i j)) (l i) (B i))
    (adm : Adm U X B) : Adm F W A := by
  obtain ⟨_,lim⟩ := adm.ui.ultralimit
  refine ⟨fubiniOn.eventually.mpr (hp.mono fun i hi => ((K i).passLaw.typed hi).1.bundle),
    SLaw.UI.of_tendsto (fubiniOn.tendsto ?_ lim)⟩
  filter_upwards [hp] with i hi
  exact (show (K i).BLink from ⟨_,_,_,hi⟩).slope

variable [∀ ω, (W ω).Core] [∀ i, FreeUl (V i)]

theorem of_pass (hp : ∀ᶠ i in U, (K i).Pass (fun j => A (z i j)) (l i) (B i)) :
    Rows U A B l :=
  hp.mono fun _ => MPass.of_pass

theorem exists_of (adm : Adm F W A)
    (eta : ∀ᶠ i in U, ∀ᶠ j in V i, (W (z i j)).η.ob (A (z i j)) = (l i).src j) :
    ∃ B, Rows U A B l := by
  obtain ⟨S,hs⟩ := adm.ui.ultralimit
  have hd : Tendsto (fun ω => (W ω).d (A ω)) F (𝓝 S.moment) :=
    hs.slMoment.congr' (adm.bundle.mono fun _ h => h.slope_moment)
  obtain ⟨d,hd,-⟩ := fubiniOn.tendsto_inner hd
  obtain ⟨c,hc⟩ := adm.ui.call 0
  unfold Rows
  apply Eventually.depChoice
  filter_upwards [eta,hd,fubiniOn.eventually.mp hc,fubiniOn.eventually.mp adm.bundle]
    with i e hd hc hb
  exact MPass.exists_of_row ⟨l i,fun j => A (z i j),hb,e,d i,hd,c,hc⟩

omit [UPTheory] in
private theorem escape {p : ι → ℝ} {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {S : Filter ℝ} [S.NeBot]
    (hp : ∀ᶠ i in U, 0 ≤ p i) (hf : ∀ i t, 0 ≤ f i t)
    (lim : ∀ t, Tendsto (fun i => f i t + p i) U (𝓝 (g t)))
    (tail : Tendsto g S (𝓝 0)) :
    Tendsto p U (𝓝 0) ∧ ∀ t, Tendsto (fun i => f i t) U (𝓝 (g t)) := by
  have h : Tendsto p U (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ hlo => hp.mono fun _ h => hlo.trans_le h, fun _ hhi => ?_⟩
    obtain ⟨t,ht⟩ := (tail.eventually (gt_mem_nhds hhi)).exists
    filter_upwards [(lim t).eventually (gt_mem_nhds ht)] with i hi
    exact lt_of_le_of_lt (le_add_of_nonneg_left (hf i t)) hi
  exact ⟨h, fun t => by simpa using (lim t).sub h⟩

theorem profile (h : Rows U A B l) (adm : Adm F W A) :
    Adm U X B ∧ ∃ p q : ι → ℝ, Tendsto p U (𝓝 0) ∧ ∀ᶠ i in U,
      MPass.Profile (fun j => A (z i j)) (l i) (B i) (p i) (q i) := by
  obtain ⟨p,hp⟩ := (Filter.Eventually.mono h fun _ hi => hi.profile).choice
  obtain ⟨q,hq⟩ := hp.choice
  obtain ⟨S,hs⟩ := adm.ui.ultralimit
  obtain ⟨ep,c⟩ := escape (hq.mono fun _ hi => hi.p_nonneg)
    (fun i => ((X i).slope (B i)).call_nonneg)
    (fun t => (fubiniOn.tendsto_iff
      (f := fun ω => ((W ω).slope (A ω)).call t)
      (hq.mono fun _ hi => hi.call t)).mp (hs.slCall t)) S.call_tail
  obtain ⟨-,d⟩ := escape (hq.mono fun _ hi => hi.q_nonneg)
    (fun i => ((X i).slope (B i)).put_nonneg)
    (fun t => (fubiniOn.tendsto_iff
      (f := fun ω => ((W ω).slope (A ω)).put t)
      (hq.mono fun _ hi => hi.put t)).mp (hs.slPut t)) S.put_tail
  exact ⟨⟨Filter.Eventually.mono h fun _ hi => hi.bundle,
    SLaw.UI.of_tendsto (SLaw.tendsto_iff.mpr ⟨c,d⟩)⟩,
    p,q,ep,hq⟩

theorem adm (h : Rows U A B l) (adm : Adm F W A) : Adm U X B :=
  (h.profile adm).1

variable {d : ∀ ω, (W ω).G.Cut} {e : ∀ i, (X i).G.Cut} {t : ℝ}

theorem lower (h : Rows U A B l) (adm : Adm F W A)
    (cut : ∀ᶠ i in U, (l i).Cut (fun j => d (z i j)) (e i))
    (ev : ∀ᶠ ω in F, (W ω).Reg (A ω) (d ω))
    (lim : Tendsto (fun ω => (W ω).deg (A ω) (d ω)) F (𝓝 t)) :
    (∀ᶠ i in U, (X i).Reg (B i) (e i)) ∧
      ∃ c, Tendsto c U (𝓝 t) ∧ ∀ᶠ i in U, c i ≤ (X i).deg (B i) (e i) := by
  obtain ⟨-,p,_,ep,hp⟩ := h.profile adm
  obtain ⟨c,hc,limc⟩ := fubiniOn.tendsto_inner lim
  have step : ∀ᶠ i in U, (X i).Reg (B i) (e i) ∧
      c i - p i ≤ (X i).deg (B i) (e i) := by
    filter_upwards [cut,fubiniOn.eventually.mp ev,hp,hc] with i hi he hp hc
    exact hp.lower hi he hc
  exact ⟨step.mono (fun _ h => h.1), fun i => c i - p i,
    (sub_zero t ▸ (limc.sub ep) : Tendsto (fun i => c i - p i) U (𝓝 t)),
    step.mono (fun _ h => h.2)⟩

theorem upper (h : Rows U A B l) (adm : Adm F W A) (hz : fubiniOn.Inj z)
    (ev : ∀ᶠ i in U, (X i).Reg (B i) (e i))
    (lim : Tendsto (fun i => (X i).deg (B i) (e i)) U (𝓝 t)) :
    ∃ d : ∀ ω, (W ω).G.Cut,
      (∀ᶠ i in U, (l i).Cut (fun j => d (z i j)) (e i)) ∧
      (∀ᶠ ω in F, (W ω).Reg (A ω) (d ω)) ∧
      Tendsto (fun ω => (W ω).deg (A ω) (d ω)) F (𝓝 t) := by
  obtain ⟨-,p,_,ep,hp⟩ := h.profile adm
  obtain ⟨x,hx⟩ := ((hp.and ev).mono fun _ h => h.1.upper h.2).depChoice
  obtain ⟨d,hd⟩ := hz.extend (X := fun ω => (W ω).G.Cut) x
  refine ⟨d, ?_, ?_, ?_⟩
  · simp only [hd]
    exact hx.mono fun _ h => h.1
  · simp only [fubiniOn.eventually,hd]
    exact hx.mono fun _ h => h.2.1
  · have lim' := lim.add ep
    rw [add_zero] at lim'
    refine fubiniOn.tendsto ?_ lim'
    simp only [hd]
    exact hx.mono fun _ h => h.2.2

end Rows
end OAI.NumberTheory.BSD.RADCOM.Coh.Limit.FlattenProof
