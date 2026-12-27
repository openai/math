module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.ReadG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Inc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMore

/-!
# Fixed-cutoff Laurent quotient

Fix a star, cutoff and high pole vector `a`. Then fixed-cutoff
meromorphic sections `gc` surject onto the direct sum of all
Laurent heads (up to depths `-a v`). Indeed any finite band
comes from increasing just that single pole. The kernel is the
finite pole stage, by bump descent.

Thus the cokernel of `gc` in the full Laurent system also has
a presentation by tails modulo the finite stage, i.e., is
already in inner Pro.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.CategoryTheory CategoryTheory Limits SharedCat Wide

universe v
variable {D : Type*} [Category* D] [Abelian D]

private lemma tail_quotient
    {A G T L H : D} (f : G ⟶ L) [Mono f] {π : L ⟶ H}
    {a : A ⟶ G} {t : T ⟶ L}
    (s : IsSES a (f ≫ π)) (b : IsSES t π) :
    ∃ i : A ⟶ T, IsSES i (t ≫ cokernel.π f) := by
  let q := IsSES.cokernel f
  have := s.mono
  have := s.epi
  have := b.mono
  let i := b.lift (a ≫ f) ((Category.assoc ..).trans s.zero)
  have w : i ≫ t = a ≫ f := b.lift_f ..
  refine ⟨i, ⟨⟨by rw [← Category.assoc, w, Category.assoc, q.zero, comp_zero], ?_⟩,
    mono_of_mono_fac w, ?_⟩⟩
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro Z x e
    let y := q.lift (x ≫ t) ((Category.assoc ..).trans e)
    have h : y ≫ f = x ≫ t := q.lift_f ..
    have z : y ≫ f ≫ π = 0 := by rw [← Category.assoc, h, Category.assoc, b.zero, comp_zero]
    refine ⟨Z, 𝟙 _, inferInstance, s.lift y z, ?_⟩
    rw [Category.id_comp]
    change x = _ ≫ i
    rw [← cancel_mono t, Category.assoc, w, s.lift_f_assoc, h]

  · rw [Preadditive.epi_iff_cancel_zero]
    intro Z g e
    rw [Category.assoc] at e
    have h : b.desc _ e = 0 := by
      rw [← cancel_epi (f ≫ π), Category.assoc, b.g_desc, cokernel.condition_assoc, comp_zero, zero_comp]
    rw [← cancel_epi (cokernel.π f), ← b.g_desc _ e, h, comp_zero, comp_zero]

private lemma tail_constant
    {A T : D} {G L H : Ind D} (f : G ⟶ L) [Mono f] {π : L ⟶ H}
    {a : Ind.yoneda.obj A ⟶ G} {t : Ind.yoneda.obj T ⟶ L}
    (s : IsSES a (f ≫ π)) (b : IsSES t π) :
    Ind.yoneda.essImage (cokernel f) := by
  obtain ⟨i,k⟩ := tail_quotient f s b
  obtain ⟨i,rfl⟩ := Ind.yoneda.map_surjective i
  let j := (ExactPair.cokernel i).map Ind.yoneda
  exact ⟨_, ⟨j.isCokernel.coconePointUniqueUpToIso k.isCokernel⟩⟩

namespace Valid

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
  {X : Raw p C} (x : Valid X) (s : p.Plays) (c : ℝ) {a : PVec p}

def gcHead (v l) : x.gc s c ⟶ (x.band s v).head l :=
  x.gcL s c ≫ (x.lparts s).π v ≫ (x.band s v).headπ l

attribute [local instance_reducible] IP.const Band.tail

@[reassoc]
lemma highGc_gcHead (v l) :
    x.highGc s c a ≫ x.gcHead s c v l =
      IP.const.map (X.expand s c a v (-a v) l le_rfl) ≫ (x.band s v).headι (-a v) l := by
  erw [gcHead, highGc_gcL_assoc, highL_π_assoc, highLv, Category.assoc,
    Band.tailι_headπ, highTail_π_assoc]
  rfl

lemma highGc_gcHead_low (v) {l} (h : l ≤ -a v) :
    x.highGc s c a ≫ x.gcHead s c v l = 0 := by
  have z : (x.band s v).headι (-a v) l = 0 :=
    (IP.const.map_isZero (x.spec.band_empty s v h)).eq_of_src _ _
  rw [highGc_gcHead, z, comp_zero]

lemma gcHead_tr (v) {l l'} (h : l' ≤ l) :
    x.gcHead s c v l ≫ (x.band s v).headTr h = x.gcHead s c v l' := by
  rw [gcHead, gcHead, Category.assoc, Category.assoc, Band.headπ_tr]

/-- Bring a section lying in all the tail kernels back to
the prescribed pole stage. -/
lemma descendPole (ha : x.rate.High s c a) {Z : Pro C}
    (z : Ind.yoneda.obj Z ⟶ x.gc s c)
    (h : ∀ v, z ≫ x.gcHead s c v (-a v) = 0) :
    ∃ y, y ≫ x.highGc s c a = z := by
  let P (b) := ∃ y, y ≫ x.highGc s c b = z
  obtain ⟨b,ab,hb⟩ := ((Filter.eventually_ge_atTop a).and (x.gc_factor s c z)).exists
  refine bump_induction (P := fun b => P b → P a) id ?_ ab hb
  rintro v d e ad de ih ⟨y,hy⟩
  have t := (x.spec.expand_ses (ha.mono ad) de).map IP.const
  have w : y ≫ IP.const.map (X.expand s c e v (-e v) (-d v) le_rfl) = 0 := by
    rw [← cancel_mono ((x.band s v).headι (-e v) (-d v)), zero_comp,
      Category.assoc, ← highGc_gcHead, ← Category.assoc, hy,
      ← x.gcHead_tr s c v (neg_le_neg (ad v)), ← Category.assoc, h, zero_comp]
  exact ih ⟨t.lift y w, by rw [← x.highGc_inc s c de.le, t.lift_f_assoc, hy]⟩

variable {x s} {Y : IP C} (Q : Parts (fun v => (x.band s v).head (-a v)) Y)

def lHeads : x.l.obj s ⟶ Y :=
  (x.lparts s).diag Q fun v => (x.band s v).headπ (-a v)

def heads : x.gc s c ⟶ Y :=
  x.gcL s c ≫ lHeads Q

@[reassoc]
lemma heads_π (v) :
    heads c Q ≫ Q.π v = x.gcHead s c v (-a v) := by
  rw [heads, lHeads, Category.assoc, Parts.diag_π]
  rfl

@[reassoc]
lemma heads_bump {v b} (ab : Bump v a b) :
    x.highGc s c b ≫ heads c Q =
      IP.const.map (X.expand s c b v (-b v) (-a v) le_rfl) ≫
        (x.band s v).headι (-b v) (-a v) ≫ Q.ι v := by
  refine Q.π_ext fun i => ?_
  rw [Category.assoc, heads_π, Category.assoc, Category.assoc]
  by_cases e : i = v
  · subst i; rw [Q.ι_π, Category.comp_id, highGc_gcHead]
  · rw [Q.ι_π_ne (Ne.symm e), comp_zero, comp_zero,
      highGc_gcHead_low _ _ _ i (neg_le_neg (ab.2 e).ge)]

lemma heads_epi (ha : x.rate.High s c a) : Epi (heads c Q) := by
  constructor
  intro Z f g e
  refine Q.ι_ext fun v => (x.band s v).head_ext fun k => ?_
  rcases le_total (-a v) k with h | h
  · exact (IP.const.map_isZero (x.spec.band_empty s v h)).eq_of_src _ _
  · let b := anchor a v k
    have ab : Bump v a b := Bump.update (le_neg.mpr h)
    have := ((x.spec.expand_ses ha ab).map IP.const).epi
    -- rewrite endpoint
    suffices (x.band s v).headι (-b v) (-a v) ≫ Q.ι v ≫ f =
        (x.band s v).headι (-b v) (-a v) ≫ Q.ι v ≫ g by
      rw [anchor.depth a v k]; exact this
    rw [← cancel_epi (IP.const.map (X.expand s c b v _ _ le_rfl)),
      ← heads_bump_assoc c Q ab, ← heads_bump_assoc c Q ab, e]

lemma heads_ses (ha : x.rate.High s c a) :
    IsSES (x.highGc s c a) (heads c Q) := by
  refine ⟨ind_exact (Q.π_ext fun i => ?_) ?_, inferInstance, heads_epi c Q ha⟩
  · rw [Category.assoc, heads_π, highGc_gcHead_low _ _ _ _ le_rfl, zero_comp]
  · intro Z z e
    exact x.descendPole s c ha z fun i => by
      rw [← heads_π c Q, ← Category.assoc, e, zero_comp]

lemma lHeads_kernel :
    ∃ (A : Pro C) (i : Ind.yoneda.obj A ⟶ x.l.obj s), IsSES i (lHeads Q) := by
  obtain ⟨A,P⟩ := partsObj (fun v => (x.band s v).tailPro (-a v))
  let T := P.map Ind.yoneda
  exact ⟨A, T.diag (x.lparts s) (fun v => (x.band s v).tailι (-a v)),
    T.isSES_of_π (x.lparts s) Q _ _ (fun v => (x.band s v).tailι (-a v))
      (fun v => (x.band s v).headπ (-a v))
      (fun _ => T.diag_π ..) (fun _ => (x.lparts s).diag_π ..)
      (fun v => (x.band s v).isSES_laur _)⟩

lemma fixed_laurent_impl (x : Valid X) (s) (c) :
    Ind.yoneda.essImage (cokernel (x.gcIn s c ≫ x.gl.app s)) := by
  rw [gcIn_gl]
  obtain ⟨a, ha⟩ := (x.rate.eventually_high s c).exists
  obtain ⟨_, Q⟩ := partsObj (fun v => (x.band s v).head (-a v))
  obtain ⟨_, _, t⟩ := lHeads_kernel Q
  exact tail_constant _ (heads_ses c Q ha) t

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
