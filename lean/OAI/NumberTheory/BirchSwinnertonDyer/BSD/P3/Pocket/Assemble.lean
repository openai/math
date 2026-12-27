module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Drop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear.Console.Offset
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear.Broadcast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Economy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.License

/-!
# Assembling the licenses and uniform arenas
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket

open _root_.CategoryTheory CategoryTheory Limits Stars Raw Common SharedCat P4 P2 Cabin

namespace Gear.Console

variable {g : Gear} (c : g.Console)
    {fee : ℝ} {pool : Set Window}
    {T U : Shape} {o : ℝ → Window} {d e : ℝ}

variable (f : g.Funds fee pool)

lemma attach {s t} {i : ℝ} (h : (g.field fee pool).Layer (T.on s) o d)
    (k : (g.field fee pool).Layer (T.on t) o d) (e : t.erase i = s)
    (m : i ∈ t) (z : o i = 0) :
    Attach i h.toOk.sharp.slot.val (shades o) k.toOk.sharp.slot.val (shades o) := by
  subst s
  exact ⟨rfl,(Finset.insert_erase m).symm,Finset.notMem_erase _ _,
    fun _ _ => rfl,fun _ _ => rfl,funext (fun _ => z)⟩

include f

lemma attach_sq (h : (g.field fee pool).Layer T o d)
    (k : (g.field fee pool).Layer U o d)
    {i} (a : Attach i h.toOk.sharp.slot.val (shades o) k.toOk.sharp.slot.val (shades o)) :
    Pro.const.map (Folio.hres c.air (a.pair_le (c.okPair h) (c.okPair k) _)) ≫
      (c.calibrator f k).symm.hom =
      (c.calibrator f h).symm.hom ≫ c.A.rk o T d U d := by
  rw [Iso.symm_hom,Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc,
    ← c.aligned f h k a.advance le_rfl]
  simp

lemma pair (h : (g.field fee pool).Layer T o d)
    {i j : ℝ} (hi : i ∈ T.leaves) (hj : j ∈ T.leaves) (hne : i ≠ j)
    (oi : o i = 0) (oj : o j = 0)
    (ci : (T.w i).mass = g.b) (cj : (T.w j).mass = g.b) :
    c.A.Square T o d ((T.face.erase i).erase j) (T.face.erase i) (T.face.erase j) T.face := by
  have mi := Shape.leaf_mem hi
  have mj := Shape.leaf_mem hj
  have ki := h.on (Finset.erase_subset i T.face)
    (Finset.mem_erase.mpr ⟨(Shape.leaf_ne hi).symm,h.root⟩)
  have kj := h.on (Finset.erase_subset j T.face)
    (Finset.mem_erase.mpr ⟨(Shape.leaf_ne hj).symm,h.root⟩)
  have k : (g.field fee pool).Layer (T.on ((T.face.erase i).erase j)) o d :=
    ki.on (Finset.erase_subset j _)
      (Finset.mem_erase.mpr ⟨(Shape.leaf_ne hj).symm,ki.root⟩)
  have a := attach k ki rfl (Finset.mem_erase.mpr ⟨hne.symm,mj⟩) oj
  have b := attach k kj Finset.erase_right_comm (Finset.mem_erase.mpr ⟨hne,mi⟩) oi
  have u := attach (t:=T.face) ki h rfl mi oi
  have v := attach (t:=T.face) kj h rfl mj oj
  obtain ⟨l,r⟩ := critical_h1 g.M.ab (c.okPair k) (c.okPair ki)
    (c.okPair kj) (c.okPair h) a b u v
    ((Spoke.mass_const _).trans (cj.trans (g.width _ (h.sub mj)).symm))
    ((Spoke.mass_const _).trans (ci.trans (g.width _ (h.sub mi)).symm)) (safe f h) (cash_in f h.toOk)
  · constructor
    · exact (l.map Pro.const).of_iso _ _ _ _
        (c.attach_sq f k ki a) (c.attach_sq f k kj b)
        (c.attach_sq f ki h u) (c.attach_sq f kj h v)
    · exact (r.map Pro.const).of_iso _ _ _ _
        (c.attach_sq f k ki a) (c.attach_sq f k kj b)
        (c.attach_sq f ki h u) (c.attach_sq f kj h v)

lemma price (hd : fee ≤ d) :
    g.D.volume * Real.log (Nat.card g.M.obj) * ((fee - Wide.deg (ticket g.S d)) / g.b)
      ≤ g.D.volume * (d * fee) := by
  have vp := g.D.volume_pos.le
  have lp : 0 ≤ Real.log (Nat.card g.M.obj) :=
    Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α:=g.M.obj)))
  have bp := g.bp
  rw [ticket_deg,mul_neg, sub_neg_eq_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ vp
  calc
    _ ≤ Real.log (Nat.card g.M.obj) * ((d + Nat.card (SPlace ℚ g.S) * d) / g.b) := by gcongr
    _ = d * (Real.log (Nat.card g.M.obj) * ((1 + (Nat.card (SPlace ℚ g.S) : ℝ)) / g.b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f.absorb (zero_le_one.trans (f.one.trans hd))

lemma cost (h : (g.field fee pool).Layer T o d) :
    FinLen (c.A.K T o d) ∧
    flen (c.A.K T o d) ≤ c.A.volume * (d * fee) *
      ∏ i ∈ T.leaves, (((T.w i).mass - (o i).mass) / g.b) := by
  have l := (c.okPair h).elen_h1 g.M.ab (safe f h) (cash_in f h.toOk)
  constructor
  · exact ((finLen_const _).mpr (l.trans_lt ENNReal.ofReal_lt_top).ne).iso (c.calibrator f h).symm

  rw [flen_iso (c.calibrator f h), flen_const]
  let v := ∏ i ∈ T.leaves, (((T.w i).mass - (o i).mass) / g.b)
  have vp : 0 ≤ v := Finset.prod_nonneg fun i m =>
    div_nonneg (sub_nonneg.mpr (Window.mass_mono (h.over _ m))) g.bp.le
  have fp := zero_le_one.trans f.one
  have hd : fee ≤ d := WithTop.coe_le_coe.mp h.fee
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg g.D.volume_pos.le (mul_nonneg (fp.trans hd) fp)) vp)
    (l.trans (ENNReal.ofReal_le_ofReal ?_))

  let a := h.toOk.sharp.slot.val
  have prod : ∏ i ∈ blades a, (((a.spoke i).mass - (shades o i).mass) / g.D.width i) = v :=
    Finset.prod_congr rfl fun i m => congrArg₂ (· / ·)
      (congrArg₂ (· - ·) (Spoke.mass_const _) (Spoke.mass_const _))
      (g.width i (h.sub (Shape.leaf_mem m)))
  rw [prod,g.width _ (h.sub h.root)]
  exact mul_le_mul_of_nonneg_right (price f hd) vp

lemma license : c.A.License (g.field fee pool) where
  full := (c.pitch f).full
  basic := c.basic f
  cost := c.cost f
  epic := c.epic f
  share := c.shared f
  pair := c.pair f

omit f in
lemma flexible : c.A.Flexible (g.field fee pool) := by
  intro _ finite z
  obtain ⟨_,_,w⟩ := (Coaches.finite (fun _ : Unit => g.V.card) finite z).wallet g.M g.reach g.b
  exact ⟨_,c.license (w ())⟩

end Gear.Console

lemma Gear.arena {g : Gear} {fee : ℝ} {pool : Set Window}
    (f : g.Funds fee pool) :
    ∃ A : Arena (Book g.C) (g.field fee pool),
      MatchesFace g.station g.D A.F ∧ A.volume = g.D.volume := by
  obtain ⟨s,current,m⟩ := g.broadcast
  obtain ⟨c,rfl⟩ := Gear.Console.exists_of current
  obtain ⟨A,e⟩ := (c.license f).award c.flexible
  use A
  rw [e]
  exact ⟨m,rfl⟩

public theorem assemble
    (S : Finset Nat.Primes) (M : FRep (GalS ℚ S))
    (b L : ℝ) (bp : 0 < b) (lp : 1 ≤ L) (hr : L ≤ Node.reach S)
    (I : Type) (n : I → ℕ) (pool : I → Set Window)
    (h : Coaches n pool) :
    ∃ fee : Bound.Growth, (∀ x : ℝ, 1 ≤ fee x) ∧
    ∀ (C : P4.Context) (i : I) (V : Finset ℝ), V.card = n i → ↑V ⊆ C.model.axes →
    ∀ D : Sheet C, (∀ x ∈ V, D.width x = b) →
    ∃ A : Arena (Book C) ⟨V,b,L,fee V.card,pool i⟩,
      MatchesFace ((rational S).M M) D A.F ∧ A.volume = D.volume := by
  obtain ⟨fee,one,w⟩ := h.wallet M hr b
  refine ⟨fee,one,fun C i V size axes D width => ?_⟩
  let g : Gear := ⟨C,S,M,V,D,axes,b,bp,width,L,lp,hr⟩
  have f : g.Funds (fee V.card) (pool i) := by
    change Wallet S M b L V.card (pool i) _
    rw [size]
    exact w i
  exact Gear.arena f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
