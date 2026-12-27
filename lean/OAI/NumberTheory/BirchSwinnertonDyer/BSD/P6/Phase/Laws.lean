module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Played

/-!
# Characteristic on restriction; laws

An edge phase followed by any Ink operation ending at a dial reads off
the dial phase. This criterion descends and detects via complete markings.
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 Time BSD.Bound
open scoped Cut

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I J : Type} {u : I → ℝ} {v : J → ℝ} {P : Rail u}

section
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {A : Type*} [Category* A] {X X' Y Z : T ⥤ A} {k l d : T}

/-- Read operation after restriction by m. -/
def Reads (hk : 0 ≤ k) (a : Sat X X k) (m : X ⟶ Y) (p : Y ⟶ Y) : Prop :=
  a.append m = book hk (m ≫ p)

/-- Same, with a Sat in place of m. -/
def Ward (hk : 0 ≤ k) (a : Sat X X k) (g : Sat X Y d) (p : Y ⟶ Y) : Prop :=
  a.comp g = (g.append p).relax (le_add_of_nonneg_left hk)

lemma append_relax (a : Sat X X' k) (m : X' ⟶ Y) (le : k ≤ l) :
    (a.relax le).append m = (a.append m).relax le := rfl

lemma append_comp (a : Sat X X' k) (b : Sat X' Y l) (m : Y ⟶ Z) :
    (a.comp b).append m = a.comp (b.append m) := by
  refine Sat.ext fun _ _ _ => ?_
  simp only [Sat.append_app, Sat.comp_app',Category.assoc]

lemma append_twice (a : Sat X X' k) (m : X' ⟶ Y) (p : Y ⟶ Z) :
    (a.append m).append p = a.append (m ≫ p) :=
  Sat.ext fun _ _ _ => Category.assoc ..

lemma book_comp (hk : 0 ≤ k) (p : X ⟶ Y) (b : Sat Y Z d) :
    (book hk p).comp b = (b.prepend p).relax (le_add_of_nonneg_left hk) := by
  refine Sat.ext fun _ _ _ => ?_
  rw [Sat.comp_app',book_app, p.naturality,Category.assoc,b.pre]
  rfl

lemma comp_book (a : Sat X Y d) (hk : 0 ≤ k) (p : Y ⟶ Z) :
    a.comp (book hk p) = (a.append p).relax (le_add_of_nonneg_right hk) := by
  refine Sat.ext fun _ _ _ => ?_
  rw [Sat.comp_app', book_app, ← Category.assoc,a.post]
  rfl

lemma comp_prepend (a : Sat X X' k) (b : Sat Y Z d) (p : X' ⟶ Y) :
    a.comp (b.prepend p) = (a.append p).comp b := by
  refine Sat.ext fun _ _ _ => ?_
  simp only [Sat.prepend_app,Sat.append_app,Sat.comp_app',Category.assoc]

variable {hk : 0 ≤ k} {hl : 0 ≤ l} {a : Sat X X k} {m : X ⟶ Y} {p : Y ⟶ Y}

lemma Reads.relax (w : Reads hk a m p) (le : k ≤ l) :
    Reads (hk.trans le) (a.relax le) m p := by
  rw [Reads,append_relax,w]
  rfl

lemma Reads.same (w : Reads hk a m p) {b q} (v : Reads hk b m q) (eq : p = q) :
    a.append m = b.append m := by rw [w,v,eq]

lemma reads_id (hk : 0 ≤ k) (m : X ⟶ Y) :
    Reads hk ((Sat.id _).relax hk) m (𝟙 _) := by
  refine Sat.ext fun _ _ _ => ?_
  rw [Sat.append_app,Sat.relax_app,Sat.id_app,book_app,Category.comp_id]

lemma reads_zero [Preadditive A] (hk : 0 ≤ k) (m : X ⟶ Y) :
    Reads hk 0 m 0 := by
  refine Sat.ext fun _ _ _ => ?_
  rw [Sat.append_app,Sat.zero_app,book_app,comp_zero,NatTrans.app_zero,comp_zero,zero_comp]

lemma Reads.comp (w : Reads hk a m p) {b q} (v : Reads hl b m q) :
    Reads (add_nonneg hk hl) (a.comp b) m (p ≫ q) := by
  rw [Reads,append_comp,v,comp_book, ← append_twice,w,book_append,Category.assoc]
  rfl

lemma Reads.ward (w : Reads hk a m p) (b : Sat Y Z d) (q : Z ⟶ Z)
    (sq : b.prepend p = b.append q) :
    Ward hk a (b.prepend m) q := by
  rw [Ward, comp_prepend,w,book_comp]
  refine Sat.ext fun _ _ _ => ?_
  rw [Sat.relax_app,Sat.relax_app,Sat.prepend_app,NatTrans.comp_app,Sat.append_app,
    Sat.prepend_app,Category.assoc, ← Sat.prepend_app,sq,Sat.append_app,Category.assoc]

lemma Reads.test (w : Reads hk a m p) {b : Sat Z Z l} (g : Sat Z X d)
    (v : Ward hl b (g.append m) p) {e} (le : l+d ≤ e) (le' : d+k ≤ e) :
    ((b.comp g).relax le).append m = ((g.comp a).relax le').append m := by
  rw [append_relax,append_comp,v,append_relax,append_comp,w,comp_book,append_twice]
  rfl

lemma Ward.read (h : Ward hk a (Sat.ofNat m) p) : Reads hk a m p := by
  change Ward hk a (book (le_refl 0) m) p at h
  rw [Ward,comp_book,book_append] at h
  exact congrArg (fun t => Sat.relax t (add_zero k).le) h

variable [Abelian A]

lemma factor (ps : List (Cut T)) (q : Cut T) (kill : QSlot.Killed Y q)
    (g : Sat (QSlot X ps) Y d) :
    ∃ r : Sat (QSlot X (q :: ps)) Y d,
      r.prepend (QSlot.res X ps (q :: ps)
        (QSlot.killed_of_subset _ (List.subset_cons_of_subset _ (.refl _)))) = g := by
  rw [QSlot.res_cons_pi]
  have k : ∀ p ∈ [q], QSlot.Killed Y p := by simpa
  exact ⟨QSlot.downSat (F := QSlot X ps) _ g k, Sat.ext fun x y h => QSlot.π_downSat (F := QSlot X ps) _ g k x y h⟩

lemma Ward.descend {ps qs : List (Cut T)} {a : Sat (QSlot X ps) (QSlot X ps) k}
    {b : Sat (QSlot X qs) Y d} (r : QSlot.Restr X ps qs)
    (w : Ward hk a (b.prepend (QSlot.res _ _ _ r)) p) :
    Ward hk (a.descend r r) b p := by
  rw [Ward,comp_prepend] at w
  apply Sat.ext
  intro x y h
  rw [← cancel_epi ((QSlot.res _ _ _ r).app x), Sat.comp_app', ← Category.assoc,Sat.res_descend,
    ← Sat.append_app]
  have m := congrArg (fun t => Sat.app t x y h) w
  rw [Sat.comp_app'] at m
  rw [m]
  exact Category.assoc ..

end

variable {e : Crossing (hs.wx u)} {f : (hs.wx u).Depth} {F : Flavor I}
  {w : (hs.wx u).α → Wrd (hs.wx u).I} {ps : List (Cut (hs.wx u).T)}
variable {e' e'' : Crossing (hs.wx u)} {f' f'' : (hs.wx u).Depth} {F' : Flavor I}
  {w' : (hs.wx u).α → Wrd (hs.wx u).I} {ps' : List (Cut (hs.wx u).T)}

lemma Ready.mark_reads (h : Ready P e f F) (hw : (hs.wx u).Valid w)
    (a : Marker (hs.wx u).b.u) :
    Reads h.charge_nonneg (h.edge hw) (mark (P.paint hs) e w a) (h.station hw a).phase :=
  h.performed hw a

abbrev dye (P : Rail u) {d} (g : Sat ((hs.ink u).slot w ps) ((hs.ink u).slot w' ps') d) :=
  (dab P hs w ps).sat (dab P hs w' ps') g

lemma dye_pre (P : Rail u) {d qs} (g : Sat ((hs.ink u).slot w ps) ((hs.ink u).slot w' ps') d)
    (k : QSlot.Restr ((hs.ink u).pa w) qs ps) (l : QSlot.Restr ((P.paint hs).pa w) qs ps) :
    dye P (g.prepend (QSlot.res _ _ _ k)) = (dye P g).prepend (QSlot.res _ _ _ l) := by
  rw [← dab_res P k l]
  exact Dab.sat_prepend _ _ _ _ _

/-- Characteristic at the edge. -/
lemma Ready.ward_edge (h : Ready P e f F) (hw : (hs.wx u).Valid w)
    (c : Dial P e' F w' ps') (x : e.x = e'.x) (y : e.y = e'.y)
    {d} (g : Sat ((hs.ink u).slot w [e.cut]) ((hs.ink u).slot w' ps') d) :
    Ward h.charge_nonneg (h.edge hw) (dye P g) c.phase := by
  have m : Marked ((hs.ink u).slot w' ps') e.x := by rw [x]; exact c.marked
  obtain ⟨a,kill⟩ := m
  obtain ⟨r,rfl⟩ := factor _ _ kill g
  rw [dye_pre _ _ _ (QSlot.killed_of_subset _ (by simp))]
  exact (h.mark_reads hw a).ward _ _ ((h.station hw a).central c x y (Dab.rel _ _ r))

lemma Ready.ward (h : Ready P e f F) (hw : (hs.wx u).Valid w) (k : Forced e w ps)
    (c : Dial P e' F w' ps') (x : e.x = e'.x) (y : e.y = e'.y)
    {d} (g : Sat ((hs.ink u).slot w ps) ((hs.ink u).slot w' ps') d) :
    Ward h.charge_nonneg (h.on hw k) (dye P g) c.phase := by
  apply Ward.descend
  rw [← dye_pre P g ((hs.ink u).restrict k)]
  exact h.ward_edge hw c x y _

lemma Ready.reads (h : Ready P e f F) (hw : (hs.wx u).Valid w) (k : Forced e w ps)
    (c : Dial P e F w ps') (l : ps ⊆ ps') :
    Reads h.charge_nonneg (h.on hw k) (restriction (P.paint hs) w l) c.phase := by
  apply Ward.read
  have v := h.ward hw k c rfl rfl (Sat.ofNat (restriction (hs.ink u) w l))
  rw [dye,Dab.sat_ofNat,restriction,dab_res _ _ (QSlot.killed_of_subset _ l)] at v
  exact v

lemma Ready.complete (h : Ready P e f F) (hw : (hs.wx u).Valid w) (k : Forced e w ps)
    (ok : Complete (hs.wx u) ps') (l : ps ⊆ ps') :
    Dial P e F w ps' :=
  h.open_sky hw ok (k.trans (QSlot.killed_of_subset _ l))

namespace Proof

lemma central (h : Ready P e f F) (h' : Ready P e' f' F)
    (x : e.x = e'.x) (y : e.y = e'.y)
    (fr : Free (hs.wx u) ps')
    (hw : (hs.wx u).Valid w) (hw' : (hs.wx u).Valid w')
    (k : Forced e w ps) (k' : Forced e' w' ps')
    {d} (g : Sat (WX.Paint.origin (hs.wx u) w ps) (WX.Paint.origin (hs.wx u) w' ps') d)
    {d'} (a : charge e f + d ≤ d') (b : d + charge e' f' ≤ d') :
    ((h.on hw k).comp ((P.paint hs).push g)).relax a =
    (((P.paint hs).push g).comp (h'.on hw' k')).relax b := by
  rw [← (further P hs).push g]
  apply fr.sat_ext hw' _ hw
  intro qs ok l
  let c := h'.complete hw' k' ok l
  apply (h'.reads hw' k' c l).test
  have v := h.ward hw k c x y (((hs.ink u).push g).append (restriction (hs.ink u) w' l))
  rw [dye,Dab.sat_append (q := dab P hs w' ps'),restriction,
    dab_res _ _ (QSlot.killed_of_subset _ l)] at v
  exact v

lemma swap (h : Ready P e f F) (h' : Ready P e' f' F')
    (fr : Free (hs.wx u) ps) (hw : (hs.wx u).Valid w)
    (k : Forced e w ps) (k' : Forced e' w ps) :
    (h.on hw k).comp (h'.on hw k') =
    ((h'.on hw k').comp (h.on hw k)).relax (add_comm ..).le := by
  apply fr.sat_ext hw _ hw
  intro qs ok l
  let c := h.complete hw k ok l
  let c' := h'.complete hw k' ok l
  let v := h.reads hw k c l
  let v' := h'.reads hw k' c' l
  exact (v.comp v').same ((v'.comp v).relax _) (c.tuned.swap c'.tuned)

variable {b b' b'' o : I → ℝ}

lemma triangle (h : Ready P e f (.exp b)) (h' : Ready P e' f' (.exp b'))
    (h'' : Ready P e'' f'' (.exp b''))
    (x : e.x = e''.x) (y : e.y = e'.x) (z : e'.y = e''.y) (sum : b + b' = b'')
    (fr : Free (hs.wx u) ps) (hw : (hs.wx u).Valid w)
    (k : Forced e w ps) (k' : Forced e' w ps) (k'' : Forced e'' w ps)
    {d} (a : charge e f + charge e' f' ≤ d) (c : charge e'' f'' ≤ d) :
    ((h.on hw k).comp (h'.on hw k')).relax a =
    (h''.on hw k'').relax c := by
  apply fr.sat_ext hw _ hw
  intro qs ok l
  let g := h.complete hw k ok l
  let g' := h'.complete hw k' ok l
  let g'' := h''.complete hw k'' ok l
  exact (((h.reads hw k g l).comp (h'.reads hw k' g' l)).relax a).same
    ((h''.reads hw k'' g'' l).relax c) (g.tuned.triangle g'.tuned g''.tuned x y z sum)

lemma roundtrip (h : Ready P e f (.exp b)) (h' : Ready P e' f' (.exp b'))
    (x : e.x = e'.y) (y : e.y = e'.x) (sum : b + b' = 0)
    (fr : Free (hs.wx u) ps) (hw : (hs.wx u).Valid w)
    (k : Forced e w ps) (k' : Forced e' w ps) :
    (h.on hw k).comp (h'.on hw k') =
    (Sat.id _).relax (add_nonneg h.charge_nonneg h'.charge_nonneg) := by
  apply fr.sat_ext hw _ hw
  intro qs ok l
  let g := h.complete hw k ok l
  let g' := h'.complete hw k' ok l
  exact ((h.reads hw k g l).comp (h'.reads hw k' g' l)).same (reads_id _ _)
    (g.tuned.roundtrip g'.tuned x y sum)

lemma edge_ext (hw : (hs.wx u).Valid w) {d}
    {a b : Sat ((P.paint hs).slot w [e.cut]) ((P.paint hs).slot w [e.cut]) d}
    (h : ∀ i, a.append (mark (P.paint hs) e w i) = b.append (mark (P.paint hs) e w i)) : a = b :=
  let k := ((free_edge e).pm hw (P.paint hs)).toIsSheaf
  (cover P e hw).sat_ext k k h

lemma stripe_full (h : Ready P e f (.stripe o))
    (full : ∀ i, (e.p i).times ⊆ (grid (o i)).stripe)
    (hw : (hs.wx u).Valid w) :
    h.edge hw = (Sat.id _).relax h.charge_nonneg := by
  exact edge_ext hw fun a =>
    (h.mark_reads hw a).same (reads_id _ _) ((h.station hw a).tuned.stripe_full full)

lemma stripe_void (h : Ready P e f (.stripe o))
    (void : ∀ i, (e.p i).times ⊆ (grid (o i)).stripeᶜ)
    (hw : (hs.wx u).Valid w) :
    h.edge hw = 0 := by
  exact edge_ext hw fun a =>
    (h.mark_reads hw a).same (reads_zero _ _) ((h.station hw a).tuned.stripe_void void)

lemma stripe_eq (h : Ready P e f (.stripe o)) {o'} (h' : Ready P e f (.stripe o'))
    (agree : ∀ i t, t ∈ (e.p i).times →
      (t ∈ (grid (o i)).stripe ↔ t ∈ (grid (o' i)).stripe))
    (hw : (hs.wx u).Valid w) :
    h.edge hw = h'.edge hw := by
  exact edge_ext hw fun a =>
    (h.mark_reads hw a).same (h'.mark_reads hw a)
      ((h.station hw a).tuned.stripe_eq (h'.station hw a).tuned agree)

lemma saw_zero (h : Ready P e f (.saw o 0))
    (h' : Ready P e f (.exp (-o)))
    (hw : (hs.wx u).Valid w) :
    h.edge hw = h'.edge hw := by
  exact edge_ext hw fun a =>
    (h.mark_reads hw a).same (h'.mark_reads hw a)
      ((h.station hw a).tuned.saw_zero (h'.station hw a).tuned)

end Proof
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
