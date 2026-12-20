module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Match
public import OAI.NumberTheory.BSD.RADCOM.Mix.Action
public import OAI.NumberTheory.BSD.RADCOM.Cat.Conjugate
import OAI.NumberTheory.BSD.RADCOM.Mix.Shorten
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic

/-! Matching comparison commutes with literal actions. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult C13

variable {a : ℕ} {T : Tower} {W : Coh} (M : Mix T W a)
variable [W.Here]

structure Comparison (b : Frame a) (Q R : HMat ℕ)
    {ι : Type} (m : ι → LitMult T.E) : Type _ where
  src : b.OK Q
  tgt : b.OK R
  eqm : Q.onSet b.mark = R.onSet b.mark
  f : W.G.Arr
  g : HMat ℕ → W.G.Arr
  f_spec : W.SpecIso W.place (M.obj b Q) (M.obj b R) f
  g_spec {d} : b.Fits Q d → W.SpecIso W.place (M.obj b (Q-d)) (M.obj b (R-d)) (g d)
  comm (i) {d} : b.Fits Q d → Adm d (m i) →
    f ⊚ M.mult b Q d (m i) = M.mult b R d (m i) ⊚ g d

variable {b : Frame a} {Q R d : HMat ℕ}

section
variable [M.Laws] [M.Action]

lemma mult_hom (hb : b.Valid) (hd : d.On b.mark) {m} (hm : Adm d m) :
    (M.pen b).gen.Hom ((M.pen b).gen.shift d)
      (fun u => M.mult b (u+d) d m) where
  on {u} _ := by simpa only [add_sub_cancel_right] using! M.mult_on b (u+d) d m
  natural {u v s} hu hv hs := by
    have h : b.Fits (u+d) d :=
      ⟨(M.mem_dom hb).mp hu.2.2, by simpa using (M.mem_dom hb).mp hu.1, hd⟩
    have k : b.Fits (v+d) d :=
      ⟨(M.mem_dom hb).mp hv.2.2, by simpa using (M.mem_dom hb).mp hv.1, hd⟩
    simpa only [add_sub_cancel_right] using!
      M.mult_natural h k hm (s := s) (by simpa)

theorem exists_comparison [M.Energy] [T.Laws] [Match.Service]
    (sat : W.IsoSat W.place) (hq : b.OK Q) (hr : b.OK R)
    (he : Q.onSet b.mark = R.onSet b.mark)
    (hem : b.mark = ∅ → Q = R) {ι : Type} (m : ι → LitMult T.E) :
    Nonempty (M.Comparison b Q R m) := by
  obtain ⟨f,hf⟩ := M.matchesExists sat hq hr he hem
    { ga := Set.range fun x : HMat ℕ × HMat ℕ × ι => M.mult b x.1 x.2.1 (m x.2.2) }
  refine ⟨hq, hr, he, f () Q, fun d => f () (Q-d), ?_, ?_, ?_⟩
  · simpa using hf.specIso () (hq.mem M)
  · intro d hd
    simpa only [sub_add_eq_add_sub, add_sub_cancel] using hf.specIso () (hd.sub.mem M)
  · intro i d hd hm
    have k := hf.shift () () (hd.sub.mem M) (by simpa using hq.mem M)
      (M.mult_hom hq.valid hd.on hm) ⟨(_, _, i), rfl⟩ ⟨(_, _, i), rfl⟩
    simpa only [sub_add_cancel, sub_add_eq_add_sub, add_sub_cancel] using k

end

namespace Comparison
variable {M} {ι : Type} {m : ι → LitMult T.E} (c : M.Comparison b Q R m)

include c in
lemma fits : b.Fits Q d ↔ b.Fits R d :=
  ⟨fun h => h.of_mark_le c.tgt.width c.eqm.le,
    fun h => h.of_mark_le c.src.width c.eqm.ge⟩

lemma conj (i) (hr : b.Fits R d) (hm : Adm d (m i)) :
    Arr.Conj (c.g d) c.f (M.mult b Q d (m i)) (M.mult b R d (m i)) where
  on := by
    rw [(c.g_spec (c.fits.mpr hr)).on.src, c.f_spec.on.src]
    exact M.mult_on ..
  on' := by
    rw [(c.g_spec (c.fits.mpr hr)).on.tgt, c.f_spec.on.tgt]
    exact M.mult_on ..
  leftIso := (c.g_spec (c.fits.mpr hr)).iso
  rightIso := c.f_spec.iso
  eq := c.comm i (c.fits.mpr hr) hm

abbrev fred (p : Nat.Primes) (h : ℝ) :=
  (W.place p).shadow h (M.obj b Q) (M.obj b R) c.f

lemma fred_on (p : Nat.Primes) (h : ℝ) :
    c.fred p h :ₒ (W.place p).red h (M.obj b Q) ⟶ (W.place p).red h (M.obj b R) :=
  (W.place p).shadow_on ..


abbrev gred (p : Nat.Primes) (h : ℝ) (d : HMat ℕ) :=
  (W.place p).shadow h (M.obj b (Q-d)) (M.obj b (R-d)) (c.g d)

lemma redConj [M.Action] (p : Nat.Primes) {h} (hh : 0 ≤ h)
    (i) (hr : b.Fits R d) (hm : Adm d (m i)) :
    Arr.Conj (c.gred p h d) (c.fred p h)
      (M.redMult (W.place p) h b Q d (m i)) (M.redMult (W.place p) h b R d (m i)) := by
  have hq := c.fits.mpr hr
  have sq := M.spec_mult p hh hq hm
  have sr := M.spec_mult p hh hr hm
  have sf := c.f_spec.specializes p hh
  have sg := (c.g_spec hq).specializes p hh
  refine ⟨?_, ?_, (c.g_spec hq).shadow_iso p hh, c.f_spec.shadow_iso p hh, ?_⟩
  · rw [gred, fred, sg.on'.src, sf.on'.src]; exact sq.on'
  · rw [gred, fred, sg.on'.tgt, sf.on'.tgt]; exact sr.on'
  · have k := sf.comp sq (W.extended p)
    rw [c.comm i hq hm] at k
    exact k.unique (sr.comp sg (W.extended p))

end Comparison

end OAI.NumberTheory.BSD.RADCOM.Mix
