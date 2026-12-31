module

public import OAI.NumberTheory.Langlands.BlochKato.Section.IntFam

/-!
# Clearing principal denominators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace IntFam

variable {D : DivSys} (A : IntFam D)

lemma cut_ord {p} (hp : 0 ≤ p) {x y} :
    A.cut p x ≤ A.cut p y ↔ x ≤ y := by
  constructor
  · intro h
    apply A.reflect
    intro w
    rw [← add_sub_cancel_right w (D.deg p), ← A.ell_cut _ hp]
    exact (A.ell _).zero h
  · intro h
    apply A.reflect
    intro w
    rw [A.ell_cut _ hp]
    exact (A.ell _).zero h

/-- Restrict to a principal sub-box, undoing the cut. -/
def uncut (p : D.pr) (x : A) : A :=
  ⨆ y : {y : A // A.cut p y ≤ x}, y.val

lemma cut_gc {p} (hp : 0 ≤ p) : GaloisConnection (A.cut p) (A.uncut p) := by
  intro x y
  refine ⟨fun h => le_iSup (fun v : {v : A // A.cut p v ≤ y} => v.val) ⟨x,h⟩, fun h => ?_⟩
  obtain ⟨z,e⟩ := A.cut_range hp (inf_le_right (a := y))
  suffices x ≤ z from ((A.cut_ord hp).mpr this).trans (e.le.trans inf_le_left)
  refine h.trans (iSup_le fun v => (A.cut_ord hp).mp ?_)
  rw [e]
  exact le_inf v.2 ((A.cut_ord hp).mpr le_top)

lemma cut_uncut {p} (hp : 0 ≤ p) (x : A) :
    A.cut p (A.uncut p x) = x ⊓ A.cut p ⊤ := by
  refine le_antisymm (le_inf ((A.cut_gc hp).l_u_le x) ((A.cut_ord hp).mpr le_top)) ?_
  obtain ⟨y,e⟩ := A.cut_range hp (inf_le_right (a := x))
  rw [← e, A.cut_ord hp, ← A.cut_gc hp]
  exact e.le.trans inf_le_left

lemma uncut_cut {p} (hp : 0 ≤ p) (x : A) : A.uncut p (A.cut p x) = x := by
  apply le_antisymm ((A.cut_ord hp).mp ((A.cut_gc hp).l_u_le _))
  exact (A.cut_gc hp).le_u_l _

lemma uncut_add {p q} (hp : 0 ≤ p) (hq : 0 ≤ q) (x : A) :
    A.uncut p (A.uncut q x) = A.uncut (q+p) x := by
  apply eq_of_forall_le_iff
  intro y
  rw [← A.cut_gc hp, ← A.cut_gc hq, ← A.cut_gc (add_nonneg hq hp), A.cut_add hq hp]

lemma uncut_iSup {p} (hp : 0 ≤ p) {ι : Type} {x : ι → A} (h : Directed (· ≤ ·) x) :
    A.uncut p (⨆ i, x i) = ⨆ i, A.uncut p (x i) := by
  apply (Function.LeftInverse.injective (A.uncut_cut hp))
  rw [(A.cut_gc hp).l_iSup, A.cut_uncut hp, iSup_inf_dir h]
  exact iSup_congr fun i => (A.cut_uncut hp _).symm

/-- A fractional family viewed in every denominator box. -/
@[ext] structure Pouch where
  box : D.pr → A
  compat {p q} (h : p ≤ q) : A.uncut (q-p) (box q) = box p

namespace Pouch

variable {A} {p q r : D.pr} {x y : A} {u v : A.Pouch}

lemma lock (u : A.Pouch) (h : p ≤ q) :
    A.cut (q-p) (u.box p) = u.box q ⊓ A.cut (q-p) ⊤ := by
  rw [← u.compat h, A.cut_uncut (sub_nonneg.mpr h)]

instance : PartialOrder A.Pouch :=
  PartialOrder.lift box (fun _ _ e => Pouch.ext e)

lemma le_iff : u ≤ v ↔ ∀ p, u.box p ≤ v.box p := Iff.rfl

lemma mono (p) : Monotone (fun u : A.Pouch => u.box p) := fun _ _ h => h p

lemma big_le (p) (h : ∀ q, p ≤ q → u.box q ≤ v.box q) : u ≤ v := by
  intro q
  obtain ⟨r,rp,rq⟩ := exists_ge_ge p q
  rw [← u.compat rq, ← v.compat rq]
  exact (A.cut_gc (sub_nonneg.mpr rq)).monotone_u (h r rp)

lemma big_eq (p) (h : ∀ q, p ≤ q → u.box q = v.box q) : u = v :=
  le_antisymm (big_le p fun q k => (h q k).le) (big_le p fun q k => (h q k).ge)

def embedBox (p : D.pr) (x : A) (q : D.pr) : A :=
  let r := (exists_ge_ge p q).choose
  A.uncut (r-q) (A.cut (r-p) x)

private lemma embed_eq (hr : p ≤ r) (kr : q ≤ r) (x : A) :
    embedBox p x q = A.uncut (r-q) (A.cut (r-p) x) := by
  let t := (exists_ge_ge p q).choose
  obtain ⟨ht,kt⟩ : p ≤ t ∧ q ≤ t := (exists_ge_ge p q).choose_spec
  obtain ⟨w,hw,kw⟩ := exists_ge_ge r t
  have fix (s) (ps : p ≤ s) (qs : q ≤ s) (sw : s ≤ w) :
      A.uncut (w-q) (A.cut (w-p) x) = A.uncut (s-q) (A.cut (s-p) x) := by
    rw [← sub_add_sub_cancel w s q, ← sub_add_sub_cancel w s p,
      ← A.uncut_add (sub_nonneg.mpr qs) (sub_nonneg.mpr sw),
      A.cut_add (sub_nonneg.mpr sw) (sub_nonneg.mpr ps),
      A.uncut_cut (sub_nonneg.mpr sw)]
  exact (fix _ ht kt kw).symm.trans (fix _ hr kr hw)

def put (p : D.pr) (x : A) : A.Pouch where
  box := embedBox p x
  compat {q r} h := by
    obtain ⟨s,ps,rs⟩ := exists_ge_ge p r
    rw [embed_eq ps rs, embed_eq ps (h.trans rs),
      A.uncut_add (sub_nonneg.mpr h) (sub_nonneg.mpr rs), sub_add_sub_cancel]

lemma put_box (h : p ≤ q) (x : A) :
    (put p x).box q = A.cut (q-p) x := by
  rw [put]
  dsimp
  rw [embed_eq h le_rfl, sub_self]
  exact (A.cut_zero _).symm.trans ((A.cut_uncut le_rfl _).trans (by rw [A.cut_zero,inf_top_eq]))


@[simp] lemma box_put (p) (x : A) : (put p x).box p = x := by
  rw [put_box le_rfl,sub_self,A.cut_zero]

lemma gc (p) : GaloisConnection (put (A := A) p) (fun u => u.box p) := by
  intro x u
  refine ⟨fun h => by simpa using h p, fun h => big_le p ?_⟩
  intro q k
  rw [put_box k]
  exact ((A.cut_ord (sub_nonneg.mpr k)).mpr h).trans
    ((u.lock k).le.trans inf_le_left)

lemma le_put {p} : put p x ≤ put p y ↔ x ≤ y := by
  rw [gc p]; simp

instance : InfSet A.Pouch where
  sInf s := {
    box := fun p => ⨅ u : s, u.val.box p
    compat := fun h => (A.cut_gc (sub_nonneg.mpr h)).u_iInf.trans
      (iInf_congr fun u => u.val.compat h) }

instance : CompleteLattice A.Pouch := completeLatticeOfInf _ fun s =>
  ⟨fun u h p => iInf_le (fun w : s => w.val.box p) ⟨u,h⟩,
    fun _ h p => le_iInf fun w => h w.property p⟩

lemma inf_box (u v : A.Pouch) (p) : (u ⊓ v).box p = u.box p ⊓ v.box p :=
  (gc p).u_inf

lemma put_range (h : u ≤ put p ⊤) : put p (u.box p) = u := by
  apply big_eq p
  intro q k
  rw [put_box k,u.lock k,inf_eq_left]
  rw [←put_box k]
  exact h q

lemma put_inf (p) (x y : A) : put p x ⊓ put p y = put p (x ⊓ y) := by
  conv_lhs => rw [←put_range (inf_le_left.trans (le_put.mpr le_top)),inf_box,box_put,box_put]

lemma sup_box {ι : Type} {u : ι → A.Pouch} (h : Directed (· ≤ ·) u) (p) :
    (⨆ i, u i).box p = ⨆ i, (u i).box p := by
  let v : A.Pouch := {
    box := fun p => ⨆ i, (u i).box p
    compat := fun {r s} k => (A.uncut_iSup (sub_nonneg.mpr k)
      (h.mono_comp _ (mono s))).trans (iSup_congr fun i => (u i).compat k)}
  have eq : (⨆ i, u i) = v := le_antisymm
    (iSup_le fun i q => le_iSup (fun j => (u j).box q) i)
    (fun q => iSup_le fun i => le_iSup u i q)
  exact congrArg (fun z => z.box p) eq

instance : MeetCont A.Pouch where
  inf_iSup_dir {ι u} h v := by
    ext p
    rw [inf_box,sup_box h, sup_box (show Directed (· ≤ ·) (fun i => v ⊓ u i) from
      h.mono_comp _ (monotone_const.inf monotone_id))]
    simp_rw [inf_box]
    exact MeetCont.inf_iSup_dir (h.mono_comp _ (mono p)) _

def trunc (u : A.Pouch) (p) := put p (u.box p)

lemma trunc_le (u : A.Pouch) (p) : u.trunc p ≤ u := (gc p).l_u_le _

lemma trunc_mono (u : A.Pouch) : Monotone u.trunc := by
  intro p q h
  apply (gc p _ _).mpr
  change u.box p ≤ (put q _).box p
  rw [←u.compat h,←(put ..).compat h,box_put]

lemma exhaust (u : A.Pouch) : (⨆ p, u.trunc p) = u :=
  le_antisymm (iSup_le u.trunc_le) (fun p => (gc p _ _).mp (le_iSup u.trunc p))

lemma sup_pair (u v : A.Pouch) : u ⊔ v = ⨆ p, u.trunc p ⊔ v.trunc p := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun p => sup_le_sup (u.trunc_le _) (v.trunc_le _))
  · exact u.exhaust.ge.trans (iSup_mono fun _ => le_sup_left)
  · exact v.exhaust.ge.trans (iSup_mono fun _ => le_sup_right)

lemma pair_dir (u v : A.Pouch) : Directed (· ≤ ·) (fun p => u.trunc p ⊔ v.trunc p) :=
  (u.trunc_mono.sup v.trunc_mono).directed_le

lemma put_inf_right (p) (x : A) (u : A.Pouch) :
    put p x ⊓ u = put p (x ⊓ u.box p) := by
  conv_lhs => rw [←put_range (inf_le_left.trans (le_put.mpr le_top)),inf_box,box_put]

instance : IsModularLattice A.Pouch where
  sup_inf_le_assoc_of_le {u} v {w} h := by
    rw [u.sup_pair v,iSup_inf_dir (u.pair_dir v)]
    apply iSup_le
    intro p
    unfold trunc
    rw [← (gc p).l_sup,put_inf_right,sup_inf_assoc_of_le _ (h p),
      (gc p).l_sup, ← put_inf_right]
    exact sup_le_sup (u.trunc_le p) (inf_le_inf (v.trunc_le p) le_rfl)

end Pouch
end IntFam
end OAI.NumberTheory.Langlands.BlochKato.Section
