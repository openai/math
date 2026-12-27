module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.FlagGrade

/-! Implementation of subgroup and quotient laws. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro

variable {I : Type} {e : Macro I}
variable {X Y Z : I → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]


variable {p p' : e.Flock X} {q : e.Flock Y}

namespace Obj.Internal
open World

variable {x : e.Obj X} {z : e.Obj Z} {π : Wire X Y} {ι : Wire Y X}

/-- Certificate for a quotient on representatives only (no validity
of target needed). -/
structure Head (p : e.Flock X) (π : Wire X Y) (q : e.Flock Y) : Prop where
  bounded : q.Bounded
  vanishes : p.defect π q = 0
  le {Z : I → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]
    {r : e.Flock Z} (hr : r.Bounded) (f : Wire Y Z) :
    q.defect f r ≤ p.defect (f.comp π) r

structure Tail (p : e.Flock X) (ι : Wire Y X) (q : e.Flock Y) : Prop where
  bounded : q.Bounded
  vanishes : q.defect ι p = 0
  le {Z : I → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]
    {r : e.Flock Z} (hr : r.Bounded) (f : Wire Z Y) :
    r.defect f q ≤ r.defect (ι.comp f) p

lemma Head.eqn (g : Head p π q) {r : e.Flock Z} (hr : r.Bounded) (f : Wire Y Z) :
    q.defect f r = p.defect (f.comp π) r :=
  le_antisymm (g.le hr f) ((p.defect_comp q r π f).trans_eq (by rw [g.vanishes, zero_add]))

lemma Tail.eqn (g : Tail p ι q) {r : e.Flock Z} (hr : r.Bounded) (f : Wire Z Y) :
    r.defect f q = r.defect (ι.comp f) p :=
  le_antisymm (g.le hr f) ((r.defect_comp q p f ι).trans_eq (by rw [g.vanishes, add_zero]))

lemma Head.realize (g : Head p π q) (h : x.Rep p) :
    (x.out π).Rep q := by
  have v : q.Valid := Flock.valid_of_gap g.bounded
    ((g.eqn g.bounded (Wire.id _)).trans g.vanishes)
  have k (z) : D z q.obj = x.defect π z := by
    rw [D, Rep.defect v.rep (rep_flock z), Rep.defect h (rep_flock z)]
    exact g.eqn (rep_flock z).valid.bounded _
  have l : ∀ z, D z (x.out π) = x.defect π z :=
    Classical.epsilon_spec (p := fun y => ∀ z, D z y = x.defect π z) ⟨_,k⟩
  exact ⟨v, antisymm ((l _).trans ((k _).symm.trans (id_arrow q.obj)))
    ((k _).trans ((l _).symm.trans (id_arrow _)))⟩

lemma Tail.realize (g : Tail p ι q) (h : x.Rep p) :
    (x.ins ι).Rep q := by
  have v : q.Valid := Flock.valid_of_gap g.bounded
    ((g.eqn g.bounded (Wire.id _)).trans g.vanishes)
  have k (z) : q.obj.D z = z.defect ι x := by
    rw [D, Rep.defect (rep_flock z) v.rep, Rep.defect (rep_flock z) h]
    exact g.eqn (rep_flock z).valid.bounded _
  have l : ∀ z, (x.ins ι).D z = z.defect ι x :=
    Classical.epsilon_spec (p := fun y => ∀ z, D y z = z.defect ι x) ⟨_,k⟩
  exact ⟨v, antisymm ((k _).trans ((l _).symm.trans (id_arrow _)))
    ((l _).trans ((k _).symm.trans (id_arrow q.obj)))⟩

lemma grade_head (h : p.Valid)
    (hh : ∀ᶠ i in e.filter, ∃ F : Flag (X i) (Y i) (Z i),
      F.proj = π i ∧ (p i).head F.e = q i) :
    Head p π q := by
  obtain ⟨a,b,k⟩ := h.bounded
  constructor
  · refine ⟨a,b,?_⟩
    filter_upwards [hh,k] with i hz hi
    obtain ⟨F,_,hf⟩ := hz
    exact hf ▸ hi.head F
  · refine le_antisymm ?_ (Flock.defect_nonneg ..)
    rw [← h.self,Flock.gap_scale,Flock.defect]
    apply e.scale_mono
    filter_upwards [hh,k] with i hz hi
    obtain ⟨F,hj,hf⟩ := hz
    rw [← hf,← hj]
    exact hi.defect_proj_gap F
  · rintro _ _ _ r ⟨_,_,kr⟩ f
    apply e.scale_mono
    filter_upwards [hh,k,kr] with i hz hi ki
    obtain ⟨F,hj,hf⟩ := hz
    rw [← hf, Wire.comp, ← hj]
    exact hi.defect_of_proj ki F (f i)

lemma grade_tail (h : p.Valid)
    (hh : ∀ᶠ i in e.filter, ∃ F : Flag (X i) (Z i) (Y i),
      F.incl = ι i ∧ (p i).tail F.e = q i) :
    Tail p ι q := by
  obtain ⟨a,b,k⟩ := h.bounded
  constructor
  · refine ⟨a,b,?_⟩
    filter_upwards [hh,k] with i hz hi
    obtain ⟨F,_,hf⟩ := hz
    exact hf ▸ hi.tail F
  · refine le_antisymm ?_ (Flock.defect_nonneg ..)
    rw [← h.self,Flock.gap_scale,Flock.defect]
    apply e.scale_mono
    filter_upwards [hh,k] with i hz hi
    obtain ⟨F,hj,hf⟩ := hz
    rw [← hf,← hj]
    exact hi.defect_incl_gap F
  · rintro _ _ _ r ⟨_,_,kr⟩ f
    apply e.scale_mono
    filter_upwards [hh,k,kr] with i hz hi ki
    obtain ⟨F,hj,hf⟩ := hz
    rw [← hf, Wire.comp, ← hj]
    exact ki.defect_of_incl hi F (f i)

lemma Rep.head (h : x.Rep p) (Z : I → Type)
    [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]
    {f : Wire X Y} (hh : ∀ᶠ i in e.filter, ∃ F : Flag (X i) (Y i) (Z i),
      F.proj = f i ∧ (p i).head F.e = q i) :
    (x.out f).Rep q :=
  (grade_head h.valid hh).realize h

lemma Rep.tail (h : x.Rep p) (Z : I → Type)
    [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]
    {f : Wire Y X} (hh : ∀ᶠ i in e.filter, ∃ F : Flag (X i) (Z i) (Y i),
      F.incl = f i ∧ (p i).tail F.e = q i) :
    (x.ins f).Rep q :=
  (grade_tail h.valid hh).realize h

lemma Rep.perm (h : x.Rep p) {f : Wire X Y}
    (hh : ∀ᶠ i in e.filter, ∃ e' : X i ≃ Y i, (∀ a, e' a = f i a) ∧ (p i).perm e' = q i) :
    (x.out f).Rep q := by
  refine Head.realize ?_ h
  have k : ∀ᶠ i in e.filter, ∃ a : X i ≃+ Y i, (f i : X i → Y i) = a ∧
      (p i).perm a.toEquiv = q i :=
    hh.mono fun i ⟨b,t,r⟩ => ⟨{ b with map_add' := by simp [t] }, (funext t).symm, r⟩
  constructor
  · obtain ⟨a,b,hb⟩ := h.valid.bounded
    refine ⟨a,b,?_⟩
    filter_upwards [k,hb] with i ki hi
    obtain ⟨g,_,hg⟩ := ki
    exact hg ▸ hi.perm g
  · rw [← h.valid.self,Flock.gap_scale,Flock.defect]
    apply e.scale_congr
    filter_upwards [k] with i ki
    obtain ⟨g,hf,hg⟩ := ki
    rw [← hg,hf]
    exact (Sky.perm_defect id _ g.toEquiv (p i)).symm.trans (Sky.gap_perm _ _ g)
  · intro _ _ _ _ _ l
    apply e.scale_mono
    filter_upwards [k] with i ki
    obtain ⟨g,hf,hg⟩ := ki
    rw [← hg, Sky.perm_defect]
    change (p i).defect (fun a => l i (g a)) _ ≤ _
    rw [← hf]; exact le_rfl

lemma exists_grade {j : Wire Y X} {f : Wire X Z} (h : e.SES j f) :
    ∃ (T : e.Flock X → e.Flock Y) (H : e.Flock X → e.Flock Z),
      (∀ {p}, Flock.Valid p → Tail p j (T p) ∧ Head p f (H p)) ∧
      ∀ᶠ i in e.filter, ∃ F : Flag (X i) (Z i) (Y i),
        (∀ p, T p i = (p i).tail F.e) ∧ (∀ p, H p i = (p i).head F.e) := by
  classical
  let P (i) := ∃ F : Flag (X i) (Z i) (Y i), F.incl = j i ∧ F.proj = f i
  have he : ∀ᶠ i in e.filter, P i := by
    filter_upwards [h.inj,h.surj,h.exact] with i hi hs hx
    exact ⟨Flag.ofExact _ _ hi hs hx,rfl,rfl⟩
  refine ⟨fun p i => if g : P i then (p i).tail g.choose.e else (e.s i).beacon (Y i) 0,
    fun p i => if g : P i then (p i).head g.choose.e else (e.s i).beacon (Z i) 0, ?_, ?_⟩
  · intro p hp
    exact ⟨grade_tail hp (he.mono fun _ g =>
      ⟨g.choose,g.choose_spec.1,by symm; exact _root_.dite_eq_left g⟩),
      grade_head hp (he.mono fun _ g => ⟨g.choose,g.choose_spec.2,by symm; exact _root_.dite_eq_left g⟩)⟩
  · exact he.mono fun _ g => ⟨_,fun _ => _root_.dite_eq_left g,fun _ => _root_.dite_eq_left g⟩

variable (x) (x' : e.Obj X) (z)

lemma defect_out {q : Wire X Y} (hq : e.Surj q) (g : Wire Y Z) :
    (x.out q).defect g z = x.defect (g.comp q) z := by
  obtain ⟨_,_,k,_⟩ := exists_grade hq.ses
  have hx := (k (rep_flock x).valid).2
  rw [Rep.defect (hx.realize (rep_flock x)) (rep_flock z),
    Rep.defect (rep_flock x) (rep_flock z)]
  exact hx.eqn (rep_flock z).valid.bounded g

lemma defect_ins {j : Wire Y Z} (hj : e.Inj j) (f : Wire X Y) :
    x.defect f (z.ins j) = x.defect (j.comp f) z := by
  obtain ⟨_,_,k,_⟩ := exists_grade hj.ses
  have hz := (k (rep_flock z).valid).1
  rw [Rep.defect (rep_flock x) (hz.realize (rep_flock z)),
    Rep.defect (rep_flock x) (rep_flock z)]
  exact hz.eqn (rep_flock x).valid.bounded f

lemma len_ses {j : Wire Y X} {q : Wire X Z} (h : e.SES j q) :
    (x.ins j).len + (x.out q).len = x.len := by
  obtain ⟨_,_,k,ev⟩ := exists_grade h
  obtain ⟨ht,hh⟩ := k (rep_flock x).valid
  rw [add_comm, Rep.len (hh.realize (rep_flock x)), Rep.len (ht.realize (rep_flock x)),len_flock]
  dscale
  filter_upwards [ev] with i hi
  obtain ⟨F,t,l⟩ := hi
  rw [t,l,Sky.len_grade]

lemma d2_ses {j : Wire Y X} {q : Wire X Z} (h : e.SES j q) :
    (x.ins j).d2 (x'.ins j) + (x.out q).d2 (x'.out q) ≤ x.d2 x' := by
  obtain ⟨_,_,k,ev⟩ := exists_grade h
  obtain ⟨ht,hh⟩ := k (rep_flock x).valid
  obtain ⟨ht',hh'⟩ := k (rep_flock x').valid
  rw [add_comm, Rep.d2 (hh.realize (rep_flock x)) (hh'.realize (rep_flock x')),
    Rep.d2 (ht.realize (rep_flock x)) (ht'.realize (rep_flock x')), d2_flock]
  dscale
  filter_upwards [ev] with i hi
  obtain ⟨F,t,l⟩ := hi
  rw [t,t,l,l]
  exact Sky.dist_grade ..

lemma anchor_out {q : Wire X Y} (hq : e.Surj q) (a : ℝ) :
    (e.anchor X a).out q = e.anchor Y a := by
  refine (Rep.head (rep_anchor ..) q.ker.Sub ?_).unique (rep_anchor ..)
  exact hq.mono fun _ hi => ⟨Flag.ofProj _ hi,rfl,Sky.head_beacon ..⟩

lemma anchor_ins {j : Wire Y X} (hj : e.Inj j) (a : ℝ) :
    (e.anchor X a).ins j = e.anchor Y a := by
  refine (Rep.tail (rep_anchor ..) j.range.Quo ?_).unique (rep_anchor ..)
  exact hj.mono fun _ hi => ⟨Flag.ofIncl _ hi,rfl,Sky.tail_beacon ..⟩

end Obj.Internal
end BSD.Ad.Macro

end OAI.NumberTheory.BirchSwinnertonDyer
