module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CallContinuity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ZoomBack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleFull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Row
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.ShortPull
public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Finite slot recuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open Law

namespace Recut

section Copies

variable {A B C : Ac.{0}} (n : ℕ)

abbrev many (X : A) : A := bipro fun _ : Fin n => X

abbrev col (X : A) (i : Fin n) : Mor X (many n X) := bipro.incl (fun _ => X) i

def clip (X : A) : Mor (many n X) (many (n+1) X) :=
  bipro.desc fun i => col _ X i.castSucc

def Advances (X : A) (S : Mor (many (n+1) X) (many (n+1) X)) :=
  ∀ i : Fin n, col _ X i.castSucc ≫ₐ S = col _ X i.succ

theorem len_many [Abel A] [Measured A] (X : A) : len _ (many n X) = n * len _ X := by
  simp [many,Length.apply_bipro]

variable (F : AF A C) (G : AF B C) (X : A) (Y : B)

private def splice (e : IsoA (F X) (G Y)) :
    IsoA (F (many n X)) (G (many n Y)) :=
  (F.biproIso _).trans ((bipro.iso (fun _ => e)).trans (G.biproIso _).symm)

private theorem splice_col (e : IsoA (F X) (G Y)) (i : Fin n) :
    F.map (col n X i) ≫ₐ (splice n F G X Y e).hom =
      e.hom ≫ₐ G.map (col n Y i) := by simp [splice,col,many]

private theorem col_ext [Abel C] {Z : C} {f g : Mor (F (many n X)) Z}
    (h : ∀ i, F.map (col n X i) ≫ₐ f = F.map (col n X i) ≫ₐ g) :
    f = g := by
  apply (F.biproIso _).inv_epic.cancel.mp
  refine bipro.ext_out fun i => ?_
  rw [F.incl_biproIso_inv_seq,F.incl_biproIso_inv_seq]
  exact h i

end Copies

variable {R : Arith} (r : R.Radix)

theorem slots {s d : ℝ} (hs : 0 ≤ s) (n : ℕ) (hd : ((n:ℝ)+1)*s = d) (v : R.N) :
    ∃ (y : Mor (R.nObj (many n v)) (r.slot s (many (n+1) v)))
      (q : Mor (r.slot s (many (n+1) v)) (r.slot d v)), ShortExactA y q ∧
      ∀ S, Advances n v S →
        y = R.nObj.map (clip n v) ≫ₐ r.bin s (R.nObj.map S) := by
  let F := tRight (R.nObj v)
  let e := splice n R.nObj F v (tUnit _) (tLUnit _).symm
  let k := splice (n+1) F (r.slot s) (r.l s) v (.refl _)
  refine ⟨e.hom ≫ₐ F.map (r.adj s n) ≫ₐ k.hom,
    k.inv ≫ₐ F.map (r.digits s n d),
    (R.exact_right (R.nObj v) (r.short_digits hs n hd)).of_iso
      e.symm k (.refl _) ?_ ?_, ?_⟩
  · exact (e.inv_hom_seq _).symm
  · exact (Mor.seq_aid _).trans (k.hom_inv_seq _).symm
  intro S h
  refine col_ext _ R.nObj v fun i => ?_
  have hc : col n v i ≫ₐ clip n v = col _ v i.castSucc := bipro.incl_desc ..
  rw [← Mor.seq_assoc, splice_col, Mor.seq_assoc,
      ← Mor.seq_assoc (F.map _), ← F.map_seq, Radix.adj, bipro.incl_desc,
      AF.map_sub, AF.map_seq, AF.map_seq,
      Mor.sub_seq, Mor.seq_assoc, Mor.seq_assoc, splice_col, splice_col]
  rw [← Mor.seq_assoc (R.nObj.map _), ← AF.map_seq,hc,Radix.bin,Mor.seq_sub,Mor.seq_sub,
    ← Mor.seq_assoc (R.nObj.map _), ← AF.map_seq,h i,r.turn_nat,r.rise_nat,
    IsoA.refl_hom,Mor.aid_seq,Mor.aid_seq]
  exact congrArg₂ _ (Mor.seq_assoc ..).symm (Mor.seq_assoc ..).symm

variable {ι : Type} [Fintype ι]

private theorem pull_all {u : R.N} {B C X : R.C}
    {i : Mor (R.nObj u) B} {q : Mor B C} (h : ShortExactA i q)
    (f : ι → Mor X C) :
    ∃ (D : R.C)
      (a : Mor (R.nObj (bipro fun _ : ι => u)) D) (p : Mor D X) (g : ι → Mor D B),
      ShortExactA a p ∧
      (∀ l, a ≫ₐ g l = R.nObj.map (bipro.proj _ l) ≫ₐ i) ∧
      (∀ l, p ≫ₐ f l = g l ≫ₐ q) := by
  have e : ShortExactA (bipro.map fun _ : ι => i) (bipro.map fun _ : ι => q) :=
    ⟨(bipro.monic_map_iff _).mpr fun _ => h.monic,
      (bipro.exact_map_iff ..).mpr fun _ => h.exact,
      (bipro.epic_map_iff _).mpr fun _ => h.epic⟩
  obtain ⟨D,a,p,m,hp⟩ := e.exists_pull (bipro.lift f)
  let j := R.nObj.biproIso (fun _ : ι => u)
  refine ⟨_,j.hom ≫ₐ a,p,(fun l => m ≫ₐ bipro.proj _ l),
    hp.top.of_iso j.symm (.refl _) (.refl _) (by simp) (by simp),
    fun l => ?_,fun l => ?_⟩
  · rw [Mor.seq_assoc, ← Mor.seq_assoc a,hp.left,bipro.map_proj, AF.biproIso_hom_proj_seq]
  · rw [← bipro.lift_proj f l, ← Mor.seq_assoc, hp.right, Mor.seq_assoc,
      bipro.map_proj, Mor.seq_assoc]

/-- A recut port with two neutral lattices and small rank losses. -/
structure Swatch (r : R.Radix) (n : ℕ) (ι : Type) [Fintype ι] where
  v : R.N
  X : R.Bundle
  f : ι → Mor X.obj (r.slot 1 (many (n+1) v))
  y : Mor (R.nObj (many n v)) (r.slot 1 (many (n+1) v))
  y_monic : y.Monic
  y_col (S) : Advances n v S →
    y = R.nObj.map (clip n v) ≫ₐ r.bin 1 (R.nObj.map S)
  x : Mor (R.nObj (bipro fun _ : ι => many n v)) X.obj
  x_monic : x.Monic
  square (l) : x ≫ₐ f l = R.nObj.map (bipro.proj _ l) ≫ₐ y
  high : SlopeGE 0 X.obj

variable {r} {n : ℕ}

namespace Swatch

variable (w : Swatch r n ι)

abbrev W : R.N := many (n+1) w.v
abbrev U : R.N := many n w.v
abbrev K : R.N := bipro fun _ : ι => w.U

abbrev format : Fmt R.C ι := ⟨_,_,w.f⟩

def shortX := w.X.rank - len _ w.K

theorem len_K : len _ w.K = Fintype.card ι * len _ w.U := by
  simp [K,Length.apply_bipro]

theorem len_W : len _ w.W = len _ w.U + len _ w.v := by
  rw [W,U,len_many,len_many,Nat.cast_succ]; ring

end Swatch

/-- A high-source port to a slot. -/
structure Pin (r : R.Radix) (t : ℝ) (ι : Type) where
  v : R.N
  X : R.Bundle
  f : ι → Mor X.obj (r.slot t v)
  high : SlopeGE 0 X.obj

abbrev Pin.format {t} (g : Pin r t ι) : Fmt R.C ι := ⟨_,_,g.f⟩

def factor (n : ℕ) : {x : ℝ // 0 < x} := ⟨(n:ℝ)+1,by positivity⟩

theorem recut [Compatible R] [ExRegAPI] (g : Pin r (factor n) ι) :
    ∃ w : Swatch r n ι, callPort w.format = callPort g.format ∧
      w.v = g.v ∧ w.shortX = g.X.rank := by
  obtain ⟨y,q,hy,col⟩ := slots r (s := 1) (d := factor n) zero_le_one n (mul_one _) g.v
  obtain ⟨D,x,p,f,hx,sq,j⟩ := pull_all hy g.f
  have : IsBundle D := IsBundle.of_exact hx
  let w : Swatch r n ι :=
    ⟨g.v,.of D,f,y,hy.monic,col,x,hx.monic,sq,
      SlopeGE.extension hx (pitch_nObj _).ge g.high⟩
  refine ⟨w, callPort_intertwine ((pitch_nObj _).callIso hx)
    ((pitch_nObj _).callIso hy) (fun l => (j l).symm), rfl, ?_⟩
  rw [Swatch.shortX, w.X.rank_eq_rk, g.X.rank_eq_rk]
  exact sub_eq_iff_eq_add.mpr ((R.rk_exact hx).trans
    ((congrArg (· + _) (rk_nObj _)).trans (add_comm ..)))

end Recut

variable {R : Arith} [Compatible R] (c : {x : ℝ // 0 < x})

omit [Compatible R] in
theorem net_scale (X : R.C) (t : ℝ) :
    (R.scale c).net (c * t) X = c * R.net t X := by
  unfold net; rw [mul_sub, ← mul_assoc]; rfl

theorem call_scale (X : R.C) (t : ℝ) :
    (R.scale c).call (c * t) X = c * R.call t X := by
  apply le_antisymm
  · erw [call, net_scale]
    exact mul_le_mul_of_nonneg_left
      (R.net_le_call_of_monic _ (Sb.incl_monic _)) c.2.le
  · change (c:ℝ) * R.net t (R.trunc t X).obj ≤ _
    rw [← net_scale]
    exact (R.scale c).net_le_call_of_monic _ (R.trunc t X).incl_monic

theorem call_scale_zero (X : R.C) :
    (R.scale c).call 0 X = c * R.call 0 X := by simpa using call_scale c X 0

theorem high_scale {X : R.C} (h : SlopeGE 0 X) :
    SlopeGE (R := R.scale c) 0 X := by
  apply ((R.scale c).call_eq_net_iff ..).mp
  simpa only [mul_zero] using
    ((call_scale c X 0).trans ((congrArg (_ * ·) ((R.call_eq_net_iff ..).mpr h)).trans
      (net_scale c X 0).symm))

theorem callReading_rk_scale {X Y : R.C} (f : Mor X Y) :
    (R.scale c).callReading.rk f = c * R.callReading.rk f :=
  ((congrArg₂ _ (call_scale_zero c X) (call_scale_zero c f.ker.obj)).trans (mul_sub ..).symm)

variable {ι : Type} [Fintype ι]

theorem callPort_scale (p : Fmt R.C ι) :
    (callPort (R := R.scale c) p).restrict (ZoomBack.up R c).toAF =
      (c:ℝ) • callPort p :=
  PortVal.ext (call_scale_zero c p.src) (call_scale_zero c p.tgt) fun _ =>
    callReading_rk_scale c _

namespace Recut

variable {r : R.Radix}

theorem pin_amp (g : Pin r 1 ι) (a : R.N) :
    ∃ h : Pin r 1 ι, callPort h.format = len R.N a • callPort g.format ∧
      len R.N h.v = len _ g.v * len _ a ∧ h.X.rank = g.X.rank * len _ a := by
  let e : IsoA (r.slot 1 g.v ⊗ₒ R.nObj a) (r.slot 1 (g.v ⊗ₒ a)) := tAssoc ..
  let h : Pin r 1 ι :=
    ⟨g.v ⊗ₒ a, g.X.tensor (R.ofN a),
      fun l => (g.f l ▷ₐ R.nObj a) ≫ₐ e.hom, SlopeGE.act R g.high a⟩
  have k : (g.format.map (tRight (R.nObj a))).Iso h.format :=
    ⟨.refl _,e, fun _ => (Mor.aid_seq _).symm⟩
  exact ⟨h,(callPort_iso k).symm.trans (callPort_amp ..), len_tObj ..,
    len_tObj g.X.gen (R.ofN a).gen⟩

theorem pin_scale {s : (R.scale c).Radix}
    (e : IsoA (C := R.C) (r.l 1) (s.l c)) (g : Pin r 1 ι) :
    ∃ h : Pin s c ι,
      (callPort h.format).restrict (ZoomBack.up R c).toAF = (c:ℝ) • callPort g.format ∧
      len _ h.v = len _ g.v ∧ h.X.rank = g.X.rank := by
  let j := (tRight (R.nObj g.v)).iso e
  let h : Pin s c ι :=
    ⟨ZoomBack.up R c g.v, g.X.scale c,
      fun l => g.f l ≫ₐ j.hom, high_scale c g.high⟩
  have k : Fmt.Iso (C := (R.scale c).C) g.format h.format :=
    ⟨.refl _,j,fun _ => (Mor.aid_seq _).symm⟩
  refine ⟨h, ?_,rfl,rfl⟩
  rw [← callPort_iso (R := R.scale c) k]
  exact callPort_scale c g.format

theorem swatch_exists [AllLengths R.N] [ExRegAPI] (n : ℕ)
    {s : (R.scale (factor n)).Radix} (e : IsoA (C := R.C) (r.l 1) (s.l (factor n)))
    (g : Pin r 1 ι) :
    ∃ w : Swatch s n ι,
      (callPort w.format).restrict (ZoomBack.up R (factor n)).toAF = callPort g.format ∧
      len _ w.v = len _ g.v / (factor n) ∧ w.shortX = g.X.rank / (factor n) := by
  let c := factor n
  obtain ⟨a,ha⟩ := AllLengths.exists_len (C := R.N) (c:ℝ)⁻¹
    (inv_nonneg.mpr c.2.le)
  obtain ⟨g',hp,hv,hx⟩ := pin_amp g a
  obtain ⟨g'',kp,kv,kx⟩ := pin_scale (factor n) e g'
  obtain ⟨w,wp,wv,wx⟩ := recut g''
  refine ⟨w,?_,?_,?_⟩
  · rw [wp,kp,hp,ha,smul_smul,mul_inv_cancel₀ c.2.ne',one_smul]
  · rw [wv,kv,hv,ha,div_eq_mul_inv]
  · rw [wx,kx,hx,ha,div_eq_mul_inv]

end Recut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
