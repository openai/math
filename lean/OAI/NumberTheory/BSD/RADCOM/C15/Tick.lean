module
public import OAI.NumberTheory.BSD.RADCOM.C15.Form
public import OAI.NumberTheory.BSD.RADCOM.C15.Ranging
import OAI.NumberTheory.BSD.RADCOM.Cat.Image
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

/-!
# The small-polynomial tick in the mixed system

Without a candidate it preserves rank on any wide bonded cut.
Yet block powers see the loss forced by the prime-field test.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open C15 LitMult Sheet Coh OAI.NumberTheory.HeckeWeil.AR

private lemma disjoint_chain {C : Sheet} {f g : C.Arr} {U : C.Cut}
    (mid : f.tgt = g.src) (h : U ⊓ f.ker = ⊥) (h' : f.map U ⊓ g.ker = ⊥) :
    U ⊓ (g ⊚ f).ker = ⊥ := by
  rw [Arr.ker_comp mid]
  rw [← Arr.map_inf_comap] at h'
  refine le_bot_iff.mp ((le_inf inf_le_left ?_).trans h.le)
  exact (Arr.map_le_iff_le_comap (inf_le_right.trans (Arr.comap_le_full ..))).mp h'.le

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)
  (F : Form) (d : Coord)

abbrev tick (z : Post a) (E : Curve) := F.tickMult d E z.z

abbrev tickShort (z : Post a) (P : HMat ℕ) :=
  M.short z.fr P z.sq (tick F d z T.E)

abbrev period (E : Curve) (z : Post a) (j : ℕ) : Key E :=
  ⟨(j : ℚ) • z.sq, tick F d z E ^ j⟩

lemma period_eq (E : Curve) (z : Post a) (j : ℕ) :
    period F d E z j = F.tickKey d E z.z ^ j :=
  Key.ext (Nat.cast_smul_eq_nsmul ..) rfl

variable {M} [Arithmetic] {P : HMat ℕ} {w : ℚ} {z : Post a}

lemma tick_good (z : Post a) (E : Curve) :
    Good z.sq (tick F d z E) (Form.cost E) :=
  F.good (z.sound d _)

lemma period_adm (z : Post a) (E : Curve) (j : ℕ) :
    Adm ((j : ℚ) • z.sq) (tick F d z E ^ j) := by
  rw [Nat.cast_smul_eq_nsmul]
  exact (tick_good F d z E).adm.pow _

lemma period_allows (E : Curve) {j : ℕ} (hp : z.OK P w) (hw : j < w) :
    (z.court P).Allows (period F d E z j) :=
  ⟨hp.fits hw, period_adm ..⟩

private def charge (l : List (Option KB)) : ℚ :=
  d.deg * F.tick d * l.length

omit [Arithmetic] in
private lemma charge_cons (α) (l) :
    charge F d (α::l) = d.deg * F.tick d + charge F d l := by simp [charge,mul_add,add_comm]

private lemma adm_word (E : Curve) (z : Post a) (l) :
    Adm (charge F d l • z.sq) (F.word d E z.z l) := by
  induction l with
  | nil =>
    simp only [charge,List.length_nil,Nat.cast_zero,mul_zero,zero_smul]
    exact .one
  | cons α l ih =>
    rw [charge_cons,add_smul]
    exact (d.adm_ell E z.color_z α (F.tick_pos d).le).mul ih

variable [W.Zonal] [BackAPI] [M.Transfer]

namespace Found
variable {v : W.Place} {R : ℝ} {c : ℚ} {f k x y : Post a}
  {b : M.Found v R c f k x y} {U : W.G.Back.Cut}
  [M.Action] [M.Alignment]

omit [M.Transfer] in
private lemma disjoint_word (no : ¬ ∃ α, b.Located d α) (l)
    (bond : b.Bond P U) (hp : k.OK P w) (hw : 10 + charge F d l < w) :
    U ⊓ (M.short k.fr P (charge F d l • k.sq) (F.word d T.E k.z l)).ker = ⊥ := by
  induction l generalizing P w U with
  | nil =>
    simp [charge,Form.word,M.short_one hp.ok]
  | cons α l ih =>
    have tp := F.tick_pos d
    have nn : 0 ≤ charge F d l := by unfold charge; positivity
    rw [charge_cons] at hw ⊢
    have e : d.deg * F.tick d < w := by linarith
    have hq := hp.sub_coord e
    have g := d.adm_ell T.E k.color_z α tp.le
    rw [add_smul]
    change U ⊓ (M.short k.fr P (d.width k.z (F.tick d) + _)
      (d.ell T.E k.z α (F.tick d) * F.word d T.E k.z l)).ker = ⊥
    rw [M.short_mul (hp.fits_coord e) (hq.fits (by linarith)) g (adm_word ..)]
    refine disjoint_chain (by simp)
      (bond.disjoint hp (fun h => no ⟨α,h⟩) tp.le (by linarith))
      (ih (bond.step hp (e := d.deg * F.tick d) (by positivity) (by linarith) g)
        hq (by linarith))

omit [Arithmetic] [W.Zonal] [BackAPI] [M.Transfer] [M.Action] [M.Alignment] in
lemma fits_tick (hp : k.OK P w) (hw : 1 < w) : k.fr.Fits P k.sq := by
  simpa using hp.fits hw

lemma Bond.tick (bond : b.Bond P U) (hp : k.OK P w) (hw : 11 < w)
    (no : ¬ ∃ α, b.Located d α) :
    U ⊓ (M.tickShort F d k P).ker = ⊥ := by
  obtain ⟨l,hl,im⟩ := F.factor d T.E k.z
  have e : charge F d l = 1 := by rw [charge,hl,mul_assoc,F.deg_tick_h]
  have g := adm_word F d T.E k l
  have h := disjoint_word F d no l bond hp (by linarith)
  rw [e,one_smul] at g h
  have fits := fits_tick hp (by linarith)
  exact le_bot_iff.mp ((inf_le_inf le_rfl
    (M.ker_le fits g fits (tick_good F d k T.E).adm (im _))).trans h.le)

end Found

namespace Session
variable {n : ℕ} {s : Session M} {U : W.G.Back.Cut}

lemma Catch.period [BackLocal]
    (c : s.Catch d n z P U) (hq : s.q ∈ F.S) (hn : 0 < n)
    (hp : z.OK P w) (wide : s.q.val * (n:ℚ) ≤ w)
    (hw : block n F.L s.q < w) :
    0.0001 * (len U * s.h) ≤
      W.bmass (s.bar (z.court P) U ⊓
        s.ker (z.court P) (period F d T.E z (block n F.L s.q))) := by
  apply le_trans c
  refine (s.v.strict_bred s.pos.le _).mono_le (inf_le_left.trans (s.bar_le ..))
    (inf_le_inf le_rfl ?_)
  have g := s.allows_phi d (by positivity) hp wide
  have k := period_allows F d T.E hp hw
  rw [period_eq] at k ⊢
  exact s.shoot k (fun _ => F.against (z.sound d _) hq s.small hn)
    (s.ker_le ..) (.single ⟨g,le_rfl⟩)

end Session
end OAI.NumberTheory.BSD.RADCOM.Mix
