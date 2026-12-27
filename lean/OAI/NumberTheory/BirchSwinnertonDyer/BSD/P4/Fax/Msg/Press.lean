module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Seal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Stitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Char

/-!
# High twist play suffices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
open _root_.CategoryTheory CategoryTheory P2 SharedCat Filter

variable {m : Msg} {C : Context} {W : WX C} [Subsingleton W.α]
    {i : W.I} {s : Cut ℝ} {c : ℝ} {d : ℕ}

lemma base_high (p : Sheet W) (x : Wrd W.I) :
    ∀ᶠ t in W.dial.rays.high,
      ((wire W).rig t x).LSE (p.rig t x) (((base p).turn t).hom x) := by
  filter_upwards [(W.station.scan (p.solid x).valid).pm.splitEpi_high (p.solid x).reg] with t h
  rw [← Sheet.Turn.ap_ink]
  rw [Sheet.Edge.turn_ink (base p)]

  have e : (p.solid x).res (base p) = QSlot.π _ _ :=
    (Category.id_comp _).symm.trans (QSlot.π_res _ [] _ _)
  have : IsSplitEpi ((Γmap ((p.solid x).res (base p))).app t) := by rw [e]; exact h
  exact Rig.lse_ap ..

private lemma char_cancel {D : Type*} [Category* D] [Preadditive D] {X Y : D}
    {n k : ℕ} (c : CharBound D n) (h : Nat.Coprime n k) {x y : X ⟶ Y} (e : k • x = k • y) : x = y := by
  have i : k • (x-y) = 0 := by rw [smul_sub,e,sub_self]
  rw [← sub_eq_zero,← one_nsmul (x-y),← h, ← addOrderOf_dvd_iff_nsmul_eq_zero]
  exact Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (c.nsmul _))
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr i)

lemma Copies.away {f : m.Blank W i s c} (e : Copies d f) (p : m.Paid d) :
    Receives d (Sat.ofNat f) := by
  intro w ne
  have k := m.dials_line i s w
  let ps := w.cuts W.dial [m.q W i s]
  suffices ∀ {z} (h : z = 0) (a : Sat (w.sense.slot 1 ps) (w.sense.slot (m.word i c) ps) z),
      m.send w.sense ps i c d = (a.relax h.le).nat →
      ((m.source_solid W i s).test w).Rel ((m.target_solid W i s c).test w)
        (Sat.ofNat f) a from
    this (by rw [op_cost]; simp) _ (send_op p ne k.listens s c)
  rintro _ rfl a ha
  rw [show a = Sat.ofNat (m.send w.sense ps i c d) by rw [ha]; simp]
  obtain ⟨j,h⟩ := m.clear_power c (m.depth s)
  apply Txn.NatRel.ofNat
  intro t
  have u := e (m.p.val ^ j) ⟨p.mul _,h _ (dvd_mul_right ..)⟩ w t
  rw [send_mul_away (ps := ps) p ne k.listens,section_nsmul,section_nsmul,Functor.map_nsmul,
    Preadditive.nsmul_comp,Preadditive.comp_nsmul] at u
  exact char_cancel w.sense.charBoundObj
    (((Nat.coprime_primes w.p.2 m.p.2).mpr (fun e => ne (Subtype.ext e))).pow ..) u

variable {f g : m.Blank W i s c}

private abbrev start (m : Msg) (i : W.I) (s : Cut ℝ) := (m.line i s).scan 1
private abbrev finish (m : Msg) (i : W.I) (s : Cut ℝ) (c : ℝ) :=
  (m.line i s).scan (m.word i c)

private def matched (d : ℕ) (f : m.Blank W i s c) (t : W.T) :=
  ((start m i s).rig t).ap ((finish m i s c).rig t) ((Γmap f).app t) =
    m.tx (m.line i s) i t c d

lemma Printed.eq (a : Printed d f) (b : Printed d g) : f = g :=
  (start m i s).ext_natRel (finish m i s c) _ a b

private lemma printed_iff : Printed d f ↔ ∀ᶠ t in W.dial.rays.high, matched d f t := by
  constructor
  · intro h
    exact .of_forall (fun t => (start m i s).ap_nat (finish m i s c) h t)
  intro h w
  exact Txn.natRel_high (w.rays_tw W.dial) ((finish m i s c).pmSense w).toIsWeak
    (h.mono fun _ x => ((start m i s).ap_eq_iff (finish m i s c) _ _).mp x w)

variable (k : m.Loaded s c d)
include k

private lemma coherent_tx (t : W.T)
    (r : Addr ((start m i s).rig t)) (a : Addr ((finish m i s c).rig t)) (j : W.α) :
    Coherent (r.signal a j (m.tx (m.line i s) i t c d)) := by
  refine faithful _ _ _ (fun w n h => ⟨(m.line i s).redTone 1 t w h,
    (m.line i s).redTone (m.word i c) t w h, ?_⟩) _
  exact (send_red k w.sense h (m.dials_line i s w) (m.dials_line i s (w.power n))
    (fun x => ((m.line i s).hard x).regSense w)
    (fun x => ((m.line i s).hard x).regSense (w.power n)) _ _).comm _

private lemma matched_scale (n : ℕ) (t : W.T) :
    matched (n*d) (n • f) t ↔
      n • (((start m i s).rig t).ap ((finish m i s c).rig t) ((Γmap f).app t)) =
        n • m.tx (m.line i s) i t c d := by
  rw [matched,tx_mul k (m.dials_line i s),section_nsmul,← Rig.ap_nat_smul]

lemma Printed.mul (a : Printed d f) (n : ℕ) : Printed (n*d) (n • f) :=
  printed_iff.mpr ((printed_iff.mp a).mono fun _ h => (matched_scale k ..).mpr (congrArg _ h))

lemma Printed.unscale {n : ℕ} (pos : 0 < n) (a : Printed (n*d) (n • f)) : Printed d f := by
  refine printed_iff.mpr ?_
  filter_upwards [printed_iff.mp a,(start m i s).represented_high,(finish m i s c).represented_high]
    with t h p q
  obtain ⟨r⟩ := addr_exists p
  obtain ⟨s⟩ := addr_exists q
  exact r.unscale s (coherent_tx k t r s) pos ((matched_scale k ..).mp h)

omit k

lemma clears_mul (d : ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in clears, P n) :
    ∀ᶠ n in clears, P (n*d) :=
  let ⟨k,pos,e⟩ := clears_iff.mp h
  clears_iff.mpr ⟨k,pos,fun _ w => e _ (dvd_mul_of_dvd_left w d)⟩

lemma Copies.eq (a : Copies d f) (b : Copies d g) : f = g :=
  let ⟨n,pos,k⟩ := clears_pos (clears_mul d (m.load s c))
  cancel_room (start m i s) (finish m i s c) pos ((a n k).eq (b n k))

lemma Copies.mul (a : Copies d f) (k : ℕ) : Copies (k*d) (k • f) := by
  intro n
  rw [← mul_assoc,← mul_smul]
  exact a _

lemma copies_one {n} (pos : 0 < n) (h : m.Loaded s c (n*d)) (a : Printed (n*d) (n • f)) :
    Copies d f := by
  intro r g
  apply Printed.unscale g pos
  rw [mul_left_comm,smul_comm]
  exact a.mul h r

lemma copy_high {n} (pos : 0 < n) (k : m.Loaded s c (n*d))
    (h : ∀ᶠ t in W.dial.rays.high, m.Thin i s t c (n*d) n) :
    ∃! f : m.Blank W i s c, Copies d f := by
  let p := m.line i s
  obtain ⟨f,hf⟩ := stitch (p.scan 1) (p.scan (m.word i c)) pos
    (fun w => m.send w.sense _ i c _)
    ((h.and (base_high p 1)).mono fun t e => e.2.lite_of_comp (g := m.tx p i t c _) e.1.lite)
  have v : Copies d f := copies_one pos k hf
  exact ⟨f,v,fun _ l => Copies.eq l v⟩

lemma Copies.thin (a : Copies d f) {n} (k : m.Loaded s c (n*d)) (t : W.T) :
    m.Thin i s t c (n*d) n := by
  refine ⟨Rig.Lite.pre ?_ (((base (m.line i s)).turn t).lift 1)⟩
  have e := (start m i s).ap_nat (finish m i s c) (a n k) t
  erw [section_nsmul] at e
  exact ⟨_,e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
