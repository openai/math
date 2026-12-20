module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

/-!
# Transfers along frame-by-frame Echo

We allow multivalued transfers to avoid coherence issues. For example,
in a limit construction each frame may get transported in multiple ways;
when dealing with the sum of two frames we can always choose to transport
each separately (but no requirement of uniqueness or canonical
compatibility with sums).

Main properties here: they preserve tight maps and score certificates;
and extend to interval completions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} [C.Length] {S T : Shell C}

/-- Frame transfers with preservation of interval calls. -/
structure EchoNet (d : Chart S ℝ) (e : Chart T ℝ)
    (L : S.F → T.F → Prop) : Prop where
  law : d.Law
  law' : e.Law
  carrier {A A'} : L A A' → T.η A' = S.η A
  plus {A A' B B'} : L A A' → L B B' → L (S.plus A B) (T.plus A' B')
  total (A) : ∃ A', L A A'
  echo {A A'} : L A A' → Echo (d.D A) (e.D A')

namespace EchoNet
variable {d : Chart S ℝ} {e : Chart T ℝ} {L : S.F → T.F → Prop}
  (h : EchoNet d e L)
include h

section transfer
variable {A : S.F} {A' : T.F} (ha : L A A')
include ha

theorem ok (ho : S.Ok A) : T.Ok A' := h.law'.ok ((h.echo ha).reg (h.law.full ho))

theorem total_deg (ho : S.Ok A) : e.d A' = d.d A := by
  rw [Chart.d, h.carrier ha]
  exact (h.echo ha).eq (h.law.full ho)

theorem tight {B B' f} (hb : L B B') (hf : d.Tight A B f) : e.Tight A' B' f where
  ok_src := h.ok ha hf.ok_src
  ok_tgt := h.ok hb hf.ok_tgt
  on := by rw [h.carrier ha, h.carrier hb]; exact hf.on
  reg := (h.echo (h.plus ha hb)).reg hf.reg
  pole_eq := by
    rw [Chart.pole, h.total_deg ha hf.ok_src, Chart.deg,
      (h.echo (h.plus ha hb)).eq hf.reg]
    exact hf.pole_eq
  deg_ker_im := by
    rw [h.total_deg ha hf.ok_src, Chart.deg, Chart.deg,
      (h.echo ha).eq (hf.ker h.law), (h.echo hb).eq (hf.im h.law)]
    exact hf.deg_ker_im

theorem scored [C.Ranked] {X : C.Ob} {α : Type*} [MeasurableSpace α]
    (ho : S.Ok A) {J : Label X.End α} {s} (hJ : J.Scored (d.D A) s) :
    J.Scored (e.D A') s where
  measurable := hJ.measurable
  integrable := hJ.integrable
  reg E := (h.echo ha).reg (hJ.reg E)
  eq hE := ((h.echo ha).eq (hJ.reg _)).trans (hJ.eq hE)
  bound {u} hu t := by
    have le := h.law'.le hu
    rw [h.carrier ha] at le
    exact (h.echo ha).bound (h.law.bot ho) (h.law.full ho)
      (fun _ _ hr => hJ.bound hr t) u ⟨bot_le, le⟩ hu

end transfer

def FreeLift (S T : Shell C) (L : S.F → T.F → Prop) (A : S.Free) (A' : T.Free) : Prop :=
  L A.base A'.base ∧ A'.slice = A.slice

theorem embed {A A'} (ha : L A A') :
    FreeLift S T L (S.embed A) (T.embed A') :=
  ⟨ha, congrArg Ob.whole (h.carrier ha)⟩

omit h in
private theorem free_score (d : Chart S ℝ) (A : S.Free) (hv : A.slice.Valid)
    {u : C.Cut} (hu : u ≤ A.obj.full) (t : ℝ) :
    (d.free.D A).score t u =
      (d.D A.base).score t (A.slice.pull u) - (d.D A.base).score t A.slice.lo := by
  rw [Deg.score, Deg.score, Deg.score, hv.len_pull hu, ← Chart.deg, Chart.free_deg]
  unfold Chart.deg
  ring

theorem free [Chart.FreeTheory] [C.Ab] :
    EchoNet d.free e.free (FreeLift S T L) where
  law := Chart.FreeTheory.law h.law
  law' := Chart.FreeTheory.law h.law'
  carrier hA := congrArg Slice.obj hA.2
  plus hA hB := ⟨h.plus hA.1 hB.1, congrArg₂ (· ⊞ ·) hA.2 hB.2⟩
  total A := by
    obtain ⟨A', ha⟩ := h.total A.base
    exact ⟨⟨A', A.slice⟩, ha, rfl⟩
  echo {A A'} hA := by
    obtain ⟨ha, hs⟩ := hA
    have he := h.echo ha
    have hsok := (Chart.FreeTheory.ok_iff h.law A).mp
    constructor
    · rintro x ⟨ho,hl,hr⟩
      have hv := hsok ho
      refine ⟨(Chart.FreeTheory.ok_iff h.law' _).mpr ?_, ?_, hs ▸ he.reg hr⟩
      · rw [hs]
        exact ⟨hv.valid, hv.host.trans (h.carrier ha).symm, he.reg hv.lo, he.reg hv.hi⟩
      · unfold Shell.Free.obj; rw [hs]; exact hl
    · rintro x ⟨ho,-,hr⟩
      rw [← Chart.deg, Chart.free_deg, hs]
      exact congrArg₂ (· - ·) (he.eq hr) (he.eq (hsok ho).lo)
    · rintro x y t b ⟨ho,xl,xr⟩ ⟨-,yl,yr⟩ hbound z ⟨xz,zy⟩ ⟨-,zl,zr⟩
      have hv := (hsok ho).valid
      rw [hs] at zr
      rw [free_score e A' (hs ▸ hv) zl, hs]
      have eq : (e.D A'.base).score t A.slice.lo = (d.D A.base).score t A.slice.lo := by
        rw [Deg.score, he.eq (hsok ho).lo]
        rfl
      rw [eq, sub_le_iff_le_add]
      refine he.bound xr yr ?_ _ ⟨A.slice.pull_mono xz, A.slice.pull_mono zy⟩ zr
      rintro w ⟨xw,wy⟩ wr
      have ew := hv.pull_push ((A.slice.lo_le_pull _).trans xw)
        (wy.trans (A.slice.pull_le_hi _))
      have wl := hv.push_le w
      have low := A.slice.push_mono xw
      have high := A.slice.push_mono wy
      rw [hv.push_pull xl] at low
      rw [hv.push_pull yl] at high
      have bnd := hbound _ ⟨low,high⟩ ⟨ho,wl,ew.symm ▸ wr⟩
      rwa [free_score d A hv wl, ew, sub_le_iff_le_add] at bnd

end EchoNet

namespace Ribbon
variable {F : Type 1}

def reframe {F' : Type 1} (R : Ribbon C F) (Y : F')
    (p n s q : Bool → F') : Ribbon C F' where
  Y := Y
  P := p
  N := n
  S := s
  Q := q
  a := R.a
  f := R.f
  b := R.b
  g := R.g
  c := R.c

variable {R : Ribbon C S.F} {L : S.F → T.F → Prop}
    {Y : T.F} {p n s q : Bool → T.F}

theorem Exact.reframe {d : Chart S ℝ} {e : Chart T ℝ}
    (hR : R.Exact d) (h : EchoNet d e L)
    (hY : L R.Y Y) (hp : ∀ i, L (R.P i) (p i)) (hn : ∀ i, L (R.N i) (n i))
    (hs : ∀ i, L (R.S i) (s i)) (hq : ∀ i, L (R.Q i) (q i)) :
    (R.reframe Y p n s q).Exact e where
  mono_a := hR.mono_a
  epi_f := hR.epi_f
  mono_g := hR.mono_g
  epi_b := hR.epi_b
  tight_a i := h.tight (hs i) (hp i) (hR.tight_a i)
  tight_f i := h.tight (hs i) hY (hR.tight_f i)
  tight_g i := h.tight hY (hq i) (hR.tight_g i)
  tight_b i := h.tight (hn i) (hq i) (hR.tight_b i)
  on_c i j := by
    change R.c i j :ₒ T.η (p i) ⟶ T.η (n j)
    rw [h.carrier (hp i), h.carrier (hn j)]
    exact hR.on_c ..
  eq := hR.eq

open Energy
variable [C.Complete] {B : Blocks} {v : Dims B} {α : Type}
  [MeasurableSpace α] {t : Trial v α}
  {d : Chart S (Form v)} {e : Chart T (Form v)}

theorem Decoration.reframe (hR : R.Decoration d t)
    (h : ∀ Z, 0 ≤ Z → EchoNet (d.test Z) (e.test Z) L)
    (hY : L R.Y Y) (hp : ∀ i, L (R.P i) (p i)) (hn : ∀ i, L (R.N i) (n i))
    (hs : ∀ i, L (R.S i) (s i)) (hq : ∀ i, L (R.Q i) (q i)) :
    (R.reframe Y p n s q).Decoration e t where
  exact Z hZ := (hR.exact _ hZ).reframe (h _ hZ) hY hp hn hs hq
  rank := by
    change (T.η Y).rk = _
    rw [(h 0 le_rfl).carrier hY, hR.rank]
  large := by
    change t.Large (T.η Y) (e.D Y)
    rw [(h 0 le_rfl).carrier hY]
    obtain ⟨J,hJ,hJ'⟩ := hR.large
    exact ⟨J,hJ,fun _ hZ => (h _ hZ).scored hY
      ((hR.exact _ hZ).tight_f false).ok_tgt (hJ' _ hZ)⟩
  pos := by
    obtain ⟨z,hz,hz'⟩ := hR.pos
    refine ⟨z,hz,fun i => ?_⟩
    have hi := (hz' i).1
    have hr := ((hR.exact _ hi).tight_a i).im (h _ hi).law
    exact ⟨hi, (((h _ hi).echo (hp i)).eq hr).trans (hz' i).2⟩
  neg := by
    obtain ⟨z,hz,hz'⟩ := hR.neg
    refine ⟨z,hz,fun i => ?_⟩
    have hi := (hz' i).1
    have hr := ((hR.exact _ hi).tight_b i).ker (h _ hi).law
    exact ⟨hi, (((h _ hi).echo (hn i)).eq hr).trans (hz' i).2⟩

/-- Can specify new ambient frames and transport the rest compatibly. -/
theorem Decoration.exists_reframe (hR : R.Decoration d t)
    (h : ∀ Z, 0 ≤ Z → EchoNet (d.test Z) (e.test Z) L)
    (hp : ∀ i, L (R.P i) (p i)) (hn : ∀ i, L (R.N i) (n i)) :
    ∃ Y s q, (R.reframe Y p n s q).Decoration e t := by
  choose m hm using (h 0 le_rfl).total
  exact ⟨_,_,_, hR.reframe h (hm _) hp hn (fun _ => hm _) (fun _ => hm _)⟩

end Ribbon
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
