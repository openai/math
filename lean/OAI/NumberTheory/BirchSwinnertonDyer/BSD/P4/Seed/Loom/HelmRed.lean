module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Helm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BreezeRed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Descends
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SkyTransport

/-!
# Reducing the helm action

We compute on sensor projectives, using compatibility of reduction
on wire points. The transaction for the peg-slot thus compares the
two projective window realizations by ordinary matrix reduction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Loom

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory Category Log

variable {R : Realization} [R.World] {p : Nat.Primes}
    (w : Loom R p)

namespace Lower
variable {m n : ℕ} (le : m ≤ n) (s : ℝ)

abbrev over (le : m ≤ n) : (w.table n).P ⥤ (w.table m).P :=
  (w.table n).redOver le


lemma regular (n : ℕ) : QSlot.Regular ((w.table n).X 1) [w.peg] := by
  let S := w.table n
  have hb : ∃ k : ℕ, w.peg ≤ k • S.net.c () := S.dur_bounded () _
  obtain ⟨k,hk⟩ := hb
  apply QSlot.regular_singleton.mpr
  refine QSlot.Reg.of_le ?_ hk
  clear hk
  induction k with
  | zero => rw [zero_nsmul]; exact QSlot.reg_zero _
  | succ k ih => rw [succ_nsmul]; exact ih.add ((S.sky 1).reg ())

lemma desc : ((w.table n).red le 1).Descends [w.peg] [w.peg] :=
  (w.table n).red_descends le 1 (regular w _) (regular w _)

abbrev down (le : m ≤ n) :
    Txn (Obj.change (over w le)) (TMap.id _) (w.slot n) (w.slot m) :=
  ((w.table n).red le 1).qslot (desc w le)

lemma rel (b : Mist p) :
    (down w le).NatRel (down w le) (w.humid n b) (w.humid m b) := by
  have eq : (w.table n).reduceA le (Mist.red p n b) = Mist.red p m b := by
    ext θ
    exact WInt.reduce_map le _
  have sky := (w.table n).red_sky le 1 () (Mist.red p n b)
  rw [eq] at sky
  exact sky (regular w n) (regular w m) ((w.moored n).live 1) ((w.moored m).live 1)
    (((w.table n).red le 1).natRel_π (desc w le))


abbrev changeF (le : m ≤ n) := Obj.change (over w le)
abbrev high (s) := (w.pane s).τ
abbrev link (le : m ≤ n) (s) :
    (changeF w le).obj ((w.pick n (high w s)).obj (w.slot n)) ⟶
      (w.pick m (high w s)).obj (w.slot m) :=
  ((down w le).app (τ p (high w s))).hom

lemma square (b) :
    (changeF w le).map ((w.pick n _).map (w.humid n b)) ≫ link w le s =
      link w le s ≫ (w.pick m _).map (w.humid m b) :=
  (rel w le b).comm _

/-- The comparison on window projectives. -/
def slope (le : m ≤ n) (s) :
    (over w le).obj (w.caseP n s) ⟶ w.caseP m s :=
  have := w.iso_flash m (w.fits s)
  (w.rep m).preimage ((changeF w le).map (w.flash n s (high w s)) ≫
    link w le s ≫ inv (w.flash m s (high w s)))

@[reassoc] lemma slope_flash :
    (w.rep m).map (slope w le s) ≫ w.flash m s (high w s) =
      (changeF w le).map (w.flash n s (high w s)) ≫ link w le s := by
  have := w.iso_flash m (w.fits s)
  rw [slope,Functor.map_preimage]
  erw [assoc,assoc,IsIso.inv_hom_id,comp_id]


lemma slope_tap (b) :
    (over w le).map (w.tap n s b) ≫ slope w le s =
      slope w le s ≫ w.tap m s b := by
  apply w.test m (w.fits s)
  rw [Functor.map_comp,Functor.map_comp,assoc,assoc,slope_flash,
    tap_flash w _ (w.fits s),slope_flash_assoc]
  change (changeF w le).map ((w.rep n).map (w.tap n s b)) ≫ _ = _
  erw [← Functor.map_comp_assoc,w.tap_flash _ (w.fits s),
    Functor.map_comp_assoc,square]

abbrev lamp (n : ℕ) (s) (x : Vec (w.pocket s)) :=
  (w.table n).breeze.fp (w.pane s) (high w s) w.peg x

/-- Equation on vectors via wire compatibility. -/
lemma lights (x : Vec (w.pocket s)) :
    (down w le).pt (lamp w n s x) =
    lamp w m s x :=
  (w.table n).breeze.txn_fp ((w.table n).red le 1) (((w.table n).withN m).breeze) ((w.table n).red_breeze le)
    (w.fits s) (w.fits s) (desc w le) _

abbrev misty (n : ℕ) (s) (x : Vec (w.pocket s)) :=
  Vec.push (w.table n).breezeOver x

lemma slope_vec (x : Vec (w.pocket s)) :
    (Vec.push (over w le) (misty w n s x)).ap (slope w le s) =
    misty w m s x := by
  have := w.iso_flash m (w.fits s)
  apply Vec.push_injective (w.rep m)
  apply Vec.ap_injective (w.flash m s (high w s))
  rw [← Vec.push_ap, ← Vec.ap_comp, slope_flash, ← Obj.vec_change_reps (over w le)]
  change (Vec.push (changeF w le) (Vec.push (w.rep n) (misty w n s x))).ap
    ((changeF w le).map (w.flash n s (high w s)) ≫ link w le s) = _
  rw [Vec.ap_comp, Vec.push_ap]
  exact Pt.mk_eq_mk.mp (lights w le s x)


abbrev start (le : m ≤ n) (s) := (over w le).obj (w.caseP n s)

def bulb (i : (w.win s).shape) : Vec (w.pocket s) :=
  Vec.mk (RawOver.liftHom (Raw.col (𝟙 _) i).hom
    (fun j _ => Proj.Hom.raw_over (𝟙 (w.pocket s)) j i))

lemma slope_matrix :
    (slope w le s).raw.matrix = (w.caseP m s).raw.proj := by
  apply Matrix.ext
  intro j i
  refine Eq.trans (congrArg (fun M => M j i) (slope w le s).raw.right_matrix.symm) ?_
  exact congrArg (fun x => x.hom.raw.matrix j ()) (slope_vec w le s (bulb w s i))

lemma proj_eq :
    (start w le s).raw.proj = (w.caseP m s).raw.proj := by
  ext j i
  exact R.red_reduce (pow_dvd_pow p.val le) ((w.win s).proj j i)

lemma lowered (b) :
    ((over w le).map (w.tap n s b)).raw.matrix =
    (w.tap m s b).raw.matrix := by
  have eq := congrArg (fun f => f.raw.matrix) (slope_tap w le s b)
  rw [Proj.Hom.raw_comp,Proj.Hom.raw_comp,Proj.Hom.matrix_comp,
    Proj.Hom.matrix_comp,slope_matrix] at eq
  have a := eq.trans (w.tap m s b).raw.right_matrix
  rw [← proj_eq w le s] at a
  exact ((over w le).map (w.tap n s b)).raw.left_matrix.symm.trans a


end Lower

abbrev frames (n : ℕ) (s) := R.evalFrame (CoeffMod.cyc (p.val ^ n)) (w.win s)

lemma helm_entry (n : ℕ) (s b i j) :
    (w.frames n s).incl i ≫ w.helm n s b ≫ (w.frames n s).proj j =
      ((w.tap n s b).raw.matrix j i).coeHom :=
  (Raw.evaluateFrame _).incl_map_proj _ (w.tap n s b).raw i j

lemma helm_reduce {m n} (le : m ≤ n) (s b) :
    w.helm n s b ≫ w.red le s = w.red le s ≫ w.helm m s b := by
  let h := pow_dvd_pow p.val le
  apply (w.frames m s).proj_ext
  intro j
  apply (w.frames n s).incl_ext
  intro i
  have ep : w.red le s ≫ (w.frames m s).proj j =
      (w.frames n s).proj j ≫ R.trans h := R.eval_map_proj _ _
  have ei : (w.frames n s).incl i ≫ w.red le s =
      R.trans h ≫ (w.frames m s).incl i := R.eval_incl_map _ _
  rw [assoc, assoc, ep, ← assoc _ (w.red le s), ei,
    ← assoc _ _ (R.trans h), ← assoc _ _ (R.trans h), helm_entry, assoc, helm_entry,
    ← Lower.lowered w le]
  exact (R.trans_red h _).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Loom
