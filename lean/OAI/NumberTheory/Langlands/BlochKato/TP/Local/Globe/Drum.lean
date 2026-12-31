module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Globe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.LineTest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Pack.CRT
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Length

/-! # Local marker witnesses in the global ring

To supply `Globe.Works`, it is enough at each Spot to find global operators:
* Isolators in the local subring solving CRT;
* Between two centers, the contact fee;
* Reconstruction from a frequency band with a paid fee;
* Line readings satisfying the Test;
* Graph readings with a few tests.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

namespace Globe
variable (G : Globe) {p : ℕ} [Fact p.Prime] (U : Spot p)

/-- Reading operator, as element of the local subring. -/
def jet (x : ℕ) (a : Intpt) (t : ℝ) := G.opAt U x (.read a t)

def low (x : ℕ) := G.jet U x 0
def clip (x : ℕ) (l h : ℝ) := G.low U x h - G.low U x l

/-- Inverse of reading a frequency band. -/
def Opens (x : ℕ) (a : Intpt) (l t u : ℝ) : Prop :=
  ∃ q : G.S, G.near U q ((l+t)*u) ∧
    q * ↑(G.jet U x a t * G.clip U x l (l+t)) = ↑(G.clip U x l (l+t)) ∧
    ↑(G.jet U x a t * G.clip U x l (l+t)) * q = (G.low U x t : G.S)

/-- Graph test at fixed bands. -/
structure Graph (x y : ℕ) (b : Intpt) (N : ℕ) (l h l' h' s : ℝ)
    (g : G.subring U) : Prop where
  low : G.low U x s * g = g
  section_low : g * G.low U x s = G.low U x s
  support : G.clip U y (l'+(l-s)/N) (h'+h/N) *
    (g * (G.clip U x l h * G.clip U y l' h')) =
      g * (G.clip U x l h * G.clip U y l' h')
  contact (β a : Intpt) (ha : (U.lens 0).ge (β^N-a) 1) (t u : ℝ) :
    G.near U (G.jet U y a u * (g *
      ((1 - G.jet U x (b*β) t) * (G.low U x h * G.low U y h'))) : G.subring U)
      (u - (t-s)/N)

structure Drum : Prop where
  gain (x a b u) (ha : (U.lens 0).ge (b-a) u) (hu : 0 ≤ u) (s t) (hst : s ≤ t) :
    G.near U (G.jet U x b s * (1 - G.jet U x a t) : G.subring U) (-((t-s)*u))
  opens {x l t a u} :
    FitsMark x l t → (U.lens 0).le a u → 0 ≤ u → G.Opens U x a l t u
  pack {ι : Type} [Fintype ι] {c : ι → Intpt} (hc : (U.lens 0).apart c)
      (x t) (ht : 0 ≤ t) (he : Fintype.card ι * t ≤ aperture x) :
    ∃ b, Pack.Inverse (G.low U x (Fintype.card ι * t)) (fun i => G.jet U x (c i) t) b
  line {x y} : x ≠ y →
    ∃ H, LineTest (G.jet U x) (G.jet U y) H (aperture x) (aperture y)
  graph {x y b} {N : ℕ} (hne : x ≠ y) (hb : (U.lens 0).unit b)
      (hN : ∃ k : ℕ, N = p^k) (l h l' h' s : ℝ) :
    0 ≤ l → l ≤ h → h ≤ aperture x →
    0 ≤ l' → l' ≤ h' → h'+h/N ≤ aperture y → 0 ≤ s → s ≤ h →
    ∃ g, G.Graph U x y b N l h l' h' s g

section extraction

open Sweep
variable {G U} {E : Point} {V : Type} [AddCommGroup V] [Module E.R V]
variable {D : ℝ} {deep : ℝ → Submodule E.R V}
    (run : (G.subring U) →+* Module.End E.R V)

private theorem run_jet (x a t) :
    run (G.jet U x a t) = (G.pens run).read x a t := rfl

private theorem run_low (x t) :
    run (G.low U x t) = (G.pens run).cut x t := rfl

private theorem run_clip (x l h) :
    run (G.clip U x l h) = ((G.pens run).cut x).clip l h := by
  rw [clip,map_sub]
  rfl

variable {run} (hp : G.Plays (E := E) U D deep run) (hm : G.Drum U)
include hp

theorem Plays.easy {d : ℝ} (hd : d ≤ 0) (v : V) : v ∈ deep d :=
  hp.deep_antitone hd (by rw [hp.deep_zero]; trivial)

theorem Plays.vanish (s : G.subring U) (h : G.near U s (-D)) (v : V) : run s v = 0 := by
  have hv := hp.gain h le_rfl hp.depth_nonneg (hp.easy le_rfl v)
  rwa [zero_add,hp.deep_last,Submodule.mem_bot] at hv

theorem Plays.preserve (s : G.subring U) {d : ℝ} {v : V} (hv : v ∈ deep d) :
    run s v ∈ deep d := by
  rcases le_total 0 d with hd|hd
  · rw [← add_zero d]
    exact hp.gain (by rw [neg_zero]; exact s.property) hd le_rfl hv
  · exact hp.easy hd _

include hm

theorem Drumming.gain {x t s d u a b v} (ha : (U.lens 0).ge (b - a) u)
    (hu : 0 ≤ u) (hst : s ≤ t) (hd : 0 ≤ d)
    (he : (G.pens run).read x a t v = 0) (hv : v ∈ deep d) :
    (G.pens run).read x b s v ∈ deep (d + (t-s)*u) := by
  have hm := hp.gain (hm.gain x a b u ha hu s t hst) hd
    (mul_nonneg (sub_nonneg.mpr hst) hu) hv
  rwa [map_mul,map_sub,map_one,Module.End.mul_apply,run_jet,run_jet,LinearMap.sub_apply,
    Module.End.one_apply,he,sub_zero] at hm

theorem Drumming.pay {x l t a u d v}
    (hf : FitsMark x l t) (ha : (U.lens 0).le a u) (hu : 0 ≤ u) (hd : d ≤ D)
    (hv : v ∈ ((G.pens run).cut x).band l (l+t))
    (hr : (G.pens run).read x a t v ∈ deep d) :
    v ∈ deep (d - (l+t)*u) := by
  have hz := mul_nonneg (add_nonneg hf.1 hf.2.1) hu
  rcases le_total d 0 with hd'|hd'
  · exact hp.easy (sub_nonpos.mpr (hd'.trans hz)) _
  have he : run (G.clip U x l (l+t)) v = v := by
    rw [run_clip]
    exact (((G.penLaws_pens run).cut x).clip_fix (le_add_of_nonneg_right hf.2.1)).mpr hv
  obtain ⟨q,hq,hql,_⟩ := hm.opens hf ha hu
  rw [← he]
  exact hp.through hq hql hz hd' hd (by rw [map_mul,Module.End.mul_apply,he]; exact hr)

theorem Drumming.graph {x y} (hne : x ≠ y) : GraphJet (U.lens D) (G.pens run) x y := by
  intro b hb N hN l h l' h' s v hl hlh hh hl' hlh' hh' hs hsh hx hy
  obtain ⟨g,hg⟩ := hm.graph hne hb hN l h l' h' s hl hlh hh hl' hlh' hh' hs hsh
  have px := (G.penLaws_pens run).cut x
  have py := (G.penLaws_pens run).cut y
  refine ⟨run g v, ?_, ?_, ?_⟩
  · rw [mem_low,← run_low,← Module.End.mul_apply,← map_mul,hg.low]
  · have hle : l' + (l-s)/N ≤ h'+h/N :=
      add_le_add hlh' (div_le_div_of_nonneg_right ((sub_le_self l hs).trans hlh)
        (Nat.cast_nonneg _))
    rw [← py.clip_fix hle]
    have hs := LinearMap.congr_fun (congrArg run hg.support) v
    simpa only [map_mul,Module.End.mul_apply,run_clip,
      (px.clip_fix hlh).mpr hx,(py.clip_fix hlh').mpr hy] using hs
  · intro β a ha z hz hz' t u hu he
    have hzg : run g z = z := by
      rw [mem_low,← run_low] at hz
      rw [← hz,← Module.End.mul_apply,← map_mul,hg.section_low]
    have hz1 := mem_low.mp (px.low_mono hsh hz)
    have hineq : u - (t-s)/N ≤ -D :=
      sub_le_iff_le_add.mpr (le_neg_add_iff_add_le.mpr ((add_comm D u).trans_le hu))
    have hc := hp.vanish _ ((hg.contact β a ha t u).mono hineq) (v-z)
    apply sub_eq_zero.mp
    simpa only [map_mul,map_one,map_sub,Module.End.mul_apply,run_jet,run_low,
      mem_low.mp hx.2,mem_low.mp hy.2,hz1,mem_low.mp hz',
      LinearMap.sub_apply,Module.End.one_apply,he,sub_sub_sub_cancel_right,hzg] using hc

theorem Drum.jv : JV (E := E) (U.lens D) (G.pens run) deep := by
  have hpens := G.penLaws_pens run
  have hs := hpens.smooth hp.finite hp.stone
  exact {
    toPenLaws := hpens
    stone := hp.stone
    finite := hp.finite
    p_pos := (Fact.out : p.Prime).pos
    depth_nonneg := hp.depth_nonneg
    deep_antitone := hp.deep_antitone
    deep_zero := hp.deep_zero
    deep_last := hp.deep_last
    deep_compact := hp.deep_compact
    run_deep := fun x n => hp.preserve (G.opAt U x n)
    gain := Drumming.gain hp hm
    pay := Drumming.pay hp hm
    interpolate := by
      intro ι _ c hc x t ht he f hf
      obtain ⟨_,hb⟩ := hm.pack hc x t ht he
      exact (hb.map run).interpolate f (fun i => hpens.read_fix (c i) (hf i))
    smooth := hs
    len_low := hpens.len_low hp.finite
    len_pair := hpens.len_pair hp.finite
    line := by
      intro x y hne
      obtain ⟨H,hH⟩ := hm.line hne
      exact ⟨fun c => ⟨fun t => run (H c t)⟩,
        LineTest.lineJet (hH.map run) hpens hne (hs y 0)⟩
    graph := Drumming.graph hp hm
  }

end extraction

end Globe

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
