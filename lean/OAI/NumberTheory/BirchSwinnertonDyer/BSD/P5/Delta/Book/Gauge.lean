module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Shelf

/-!
# Evaluation at lifted times

At a formal face I, the limiting box B evaluates to each pinned
star S. To use times lifted with integer vector m, pre-rotate by
minus the lift number at the root. The square then says: when
restricted to an output cell reading those times, evaluation and
turn equals evaluation there (including activation B_I → B_J in
case of face extension).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section
open CategoryTheory Limits

variable {ι : Type} [DecidableEq ι] {k : Schedule ι}
variable {C : Type*} [Category* C] [Preadditive C]

namespace Book
variable [HasLimitsOfSize.{0,0} C]
variable {L : Ledger k C} {t : Track k} {F : Finset ℕ ⥤ C}
    (b : Book L t F) {I J : Finset ℕ} {S T : Venue k} {m m' : ι → ℤ}

/-- Evaluation with lift correction. -/
def gauge (a : t.At I S) (m : ι → ℤ) : b.B I ⟶ L.star S :=
  b.rot I (-m S.root) ≫ b.π I (L.deep S) ≫ b.P.eval (a.ready le_rfl)

instance (a : t.At I S) (m) : IsSplitEpi (b.gauge a m) := by
  have := b.P.split (a.ready le_rfl)
  unfold gauge; infer_instance

@[reassoc]
lemma gauge_at (a : t.At I S) (m) {n : ℕ} (h : L.deep S ≤ n) :
    b.gauge a m =
      b.π I n ≫ b.P.rot (t.stage I n) (-m S.root) ≫ b.P.eval (a.ready h) := by
  rw [gauge,← b.π_drop I h,Category.assoc,rot_π_assoc,b.P.send_eval _ (a.ready h)]

@[reassoc]
lemma rot_gauge (a : t.At I S) {w} (e : t.Shift I m m' w) :
    b.rot I w ≫ b.gauge a m' = b.gauge a m := by
  rw [gauge,gauge,rot_rot_assoc,e S.root a.root]
  congr 2; omega

@[reassoc]
lemma Op.act_gauge {b : Book L t F} (o : b.Op) (a : t.At I S) (m) :
    o.act I ≫ b.gauge a m = b.gauge a m ≫ o.α.star S := by
  rw [gauge,o.act_rot_assoc,o.act_π_assoc,o.page.eval,Category.assoc,Category.assoc]

abbrev tile (a : t.At I S) (c : t.Cell I) := (b.P.star S).cut a.sub c

abbrev piece (n) (c : t.Cell I) := (b.P.seat (t.stage I n)).cut k.active_sub c

def cut (c : t.Cell I) : b.B I ⟶ b.B I :=
  b.extend (fun n => b.piece n c) (fun _ _ h => b.P.twine_send (t.drop I h) _ _ c)

@[reassoc]
lemma cut_π (c : t.Cell I) (n) : b.cut c ≫ b.π I n = b.π I n ≫ b.piece n c :=
  b.extend_π _ _ _

@[reassoc]
lemma gauge_step (s : I ⊆ J) (a : t.At I S) (d : t.At J T)
    (r : L.admits S T) {c : t.Cell J} (rd : k.Reads T.toAster (k.region c) m) :
    b.gauge a m ≫ L.step r ≫ b.tile d c =
      b.send s ≫ b.gauge d m ≫ b.tile d c := by
  have h : Relative T S.root (k.region c) (m S.root - m T.root) :=
    fun _ _ hr mt => rd hr mt ((L.turn r).sub S.root_mem)
  rw [b.gauge_at_assoc a m (le_max_left _ (L.deep T)),
    b.gauge_at_assoc d m (le_max_right (L.deep S) _),
    b.P.square r _ (d.ready (le_max_right ..)) (t.stage_le s le_rfl) d.sub h,
    send_π_assoc, b.P.constant_assoc, Rotation.comp_assoc,
    show -m S.root + (m S.root - m T.root) = -m T.root by omega]

@[reassoc]
lemma cut_send_gauge (c : t.Cell I) (s : I ⊆ J) (d : t.At J T) (m) :
    b.cut c ≫ b.send s ≫ b.gauge d m =
      b.send s ≫ b.gauge d m ≫ (b.P.star T).cut ((t.sub s).trans d.sub) c := by
  have sub : t.face I ⊆ (t.stage J (L.deep T)).face := (t.sub s).trans k.active_sub
  rw [b.gauge_at d m le_rfl]
  simp only [Category.assoc,send_π_assoc,cut_π_assoc]
  rw [(b.P.twine_send _).comm_assoc _ sub,(b.P.twine_rot ..).comm_assoc sub sub,
    b.P.twine _ sub ((t.sub s).trans d.sub)]

@[reassoc]
lemma cut_gauge (c : t.Cell I) (a : t.At I S) (m) :
    b.cut c ≫ b.gauge a m = b.gauge a m ≫ b.tile a c := by
  simpa only [send_refl,Category.id_comp] using b.cut_send_gauge c Finset.Subset.rfl a m

@[reassoc]
lemma tile_step_same (a : t.At I S) (d : t.At I T)
    (r : L.admits S T) (c : t.Cell I) :
    b.tile a c ≫ L.step r ≫ b.tile d c = L.step r ≫ b.tile d c := by
  obtain ⟨m,rd⟩ := d.exists_reads c
  rw [← cancel_epi (b.gauge a m),← b.cut_gauge_assoc,
    b.gauge_step Finset.Subset.rfl a d r rd,send_refl,
    Category.id_comp,cut_gauge_assoc,(b.P.star T).idem]

/-- Paste solutions supported on individual cells. -/
lemma paste {X : C} (s : I ⊆ J) (d : t.At J T) (m)
    (c : t.Cell J) (z : t.Cell I → (X ⟶ b.B I)) :
    (∑ u, z u ≫ b.cut u) ≫ b.send s ≫ b.gauge d m ≫ b.tile d c =
      z (k.restr (t.sub s) c) ≫ b.send s ≫ b.gauge d m ≫ b.tile d c := by
  rw [Preadditive.sum_comp,Finset.sum_eq_single (k.restr (t.sub s) c)]
  · rw [Category.assoc,cut_send_gauge_assoc,(b.P.star T).monoL]
  · intro u _ ne
    rw [Category.assoc,cut_send_gauge_assoc]
    have e : ((b.P.star T).cut ((t.sub s).trans d.sub) u) ≫ b.tile d c = 0 := by
      unfold tile
      rw [← (b.P.star T).monoL ((t.sub s).trans d.sub) d.sub (t.sub s) c,
        (b.P.star T).disjoint_assoc _ ne,zero_comp]
    simp [e]
  · simp

/-! ### Probe stars -/

abbrev slope (hI : I.Nonempty) (c : t.Cell I) (m : ι → ℤ) : Slope k :=
  ⟨t.face I,t.live I,c,m,t.seq hI.choose,Finset.mem_map_of_mem _ hI.choose_spec⟩

lemma slope_at (hI : I.Nonempty) (c : t.Cell I) (m : ι → ℤ) (big u n) :
    t.At I ((slope hI c m).venue big u n) := by
  refine ⟨rfl,(slope hI c m).short big u,fun i hi => (slope hI c m).hill_zero _ _ ?_⟩
  intro h
  obtain ⟨j,_,e⟩ := Finset.mem_map.mp h
  exact hi ⟨j,e⟩

/-- A stage-cell observation can be read from one tiny-star observation. -/
lemma probe (hI : I.Nonempty) (c : t.Cell I) (m : ι → ℤ) (n : ℕ) :
    ∃ (S : Venue k) (a : t.At I S) (f : L.star S ⟶ L.seat (t.stage I n)),
      Tiny S.toAster ∧ k.Reads S.toAster (k.region c) m ∧
      b.gauge a m ≫ b.tile a c ≫ f = b.π I n ≫ b.piece n c := by
  let x := slope hI c m
  obtain ⟨R,u,hh⟩ := x.exists_heavy false (t.stage I n) rfl (fun _ => t.stage_o I n)
    (b.P.need (t.stage I n))
  let S := x.venue false u u
  have a : t.At I S := slope_at hI c m false u u
  let e : L.deep S ≤ max (L.deep S) n := le_max_left ..
  obtain ⟨f,hf⟩ := b.P.redundant k.active_sub hh (a.ready e) (t.drop I (le_max_right ..))
  refine ⟨S,a,f ≫ b.P.rot (t.stage I n) (m S.root),x.tiny u,x.reads false u,?_⟩
  have hf' : b.gauge a m ≫ f =
      b.π I n ≫ b.P.rot (t.stage I n) (-m S.root) ≫ b.piece n c := by
    rw [b.gauge_at_assoc a m e,hf,b.P.constant_assoc,b.π_drop_assoc I (le_max_right ..)]
  have g : b.gauge a m ≫ f ≫ b.P.rot (t.stage I n) (m S.root) =
      b.π I n ≫ b.piece n c := by
    rw [← Category.assoc,hf',Category.assoc,Category.assoc,
      b.P.twine_rot _ _ k.active_sub k.active_sub c,Rotation.comp_assoc,neg_add_cancel,
      Rotation.rot_zero,Category.id_comp]
  rw [← b.cut_gauge_assoc,g,cut_π_assoc,(b.P.seat _).idem]

lemma gauge_detect {X : C} (hI : I.Nonempty) (m : ι → ℤ)
    {f g : X ⟶ b.B I}
    (h : ∀ S, Tiny S.toAster → ∀ (a : t.At I S) (c : t.Cell I),
      k.Reads S.toAster (k.region c) m →
        f ≫ b.gauge a m ≫ b.tile a c = g ≫ b.gauge a m ≫ b.tile a c) :
    f = g := by
  refine b.π_ext fun n => (b.P.seat (t.stage I n)).detect k.active_sub fun c => ?_
  obtain ⟨S,a,u,sm,rd,e⟩ := b.probe hI c m n
  rw [Category.assoc,Category.assoc,← e]
  simpa only [Category.assoc] using congrArg (· ≫ u) (h S sm a c rd)

/-!
## Reading a lifted value from the formal face

Fix an index. Cellwise lift the formal projections on large bumps via
the split evaluation, rotating back according to the index at the root.
For a tiny venue T (even on a larger face) and cell there reading the
given index, on that cell the result agrees with the projection at T,
as soon as the bump is large and deep enough: the tiny venue is either
null there or dominated.

Since observations on tiny venues read every finite stage of our
limiting box, these approximate readings have a limit (they're eventually
constant at each stage). This is the desired lifted value; the agreement
also passes to the limit since each evaluation is read at finite stage.
-/

open Filter

section Approximation

private abbrev scale : Filter (ℕ × ℕ) := atTop.curry atTop

private def approx (hI : I.Nonempty) (m : ι → ℤ) (p : ℕ × ℕ) : F.obj I ⟶ b.B I :=
  ∑ c, let a := slope_at hI c m true p.1 p.2
       (b.v.proj a ≫ section_ (b.gauge a m)) ≫ b.cut c

omit [Preadditive C] [HasLimitsOfSize.{0,0} C] in
private lemma eventually_turn (hI : I.Nonempty) (s : I ⊆ J)
    (tiny : Tiny T.toAster) (d : t.At J T) {c : t.Cell J}
    (rd : k.Reads T.toAster (k.region c) m) (hh : k.Hits T.toAster (k.region c)) :
    let x := slope hI (k.restr (t.sub s) c) m
    ∀ᶠ p in scale, L.admits (x.venue true p.1 p.2) T := by
  intro x
  obtain ⟨r,hr,h⟩ := hh
  rw [eventually_curry_iff]
  filter_upwards [x.eventually_le_of_meets T.toAster
    ((t.sub s).trans d.face.symm.subset) tiny (k.region_mono (t.sub s) c hr)
    (rd.meets hr h)] with u e
  exact L.often ((slope_at hI (k.restr (t.sub s) c) m true u 0).turn d e)

private lemma approx_spec (hI : I.Nonempty) (s : I ⊆ J)
    (tiny : Tiny T.toAster) (d : t.At J T) {c : t.Cell J}
    (rd : k.Reads T.toAster (k.region c) m) :
    ∀ᶠ p in scale,
      b.approx hI m p ≫ b.send s ≫ b.gauge d m ≫ b.tile d c =
        F.map (homOfLE s) ≫ b.v.proj d ≫ b.tile d c := by
  by_cases hh : k.Hits T.toAster (k.region c)
  · filter_upwards [eventually_turn (L:=L) hI s tiny d rd hh] with p h
    have a := slope_at hI (k.restr (t.sub s) c) m true p.1 p.2
    rw [approx,paste,← b.gauge_step s a d h rd,Category.assoc,IsSplitEpi.id_assoc,
      b.v.square_assoc s a d h]
  · simp [tile,b.P.vanish T d.sub c hh]

private lemma approx_converges (hI : I.Nonempty) (m) (n) :
    ∃ z, ∀ᶠ p in scale, b.approx hI m p ≫ b.π I n = z := by
  have h (c : t.Cell I) :
      ∃ y, ∀ᶠ p in scale, b.approx hI m p ≫ b.π I n ≫ b.piece n c = y := by
    obtain ⟨T,d,f,tiny,rd,e⟩ := b.probe hI c m n
    refine ⟨b.v.proj d ≫ b.tile d c ≫ f, ?_⟩
    filter_upwards [b.approx_spec hI Finset.Subset.rfl tiny d rd] with p hp
    rw [← e]
    simpa [send_refl] using congrArg (· ≫ f) hp
  choose y hy using h
  refine ⟨∑ c, y c, ?_⟩
  filter_upwards [eventually_all.mpr hy] with p hp
  rw [← Category.comp_id (_ ≫ _), ← (b.P.seat (t.stage I n)).sum k.active_sub,
    Category.assoc,Preadditive.comp_sum,Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun c _ => hp c

lemma read_exists (I) (m) :
    ∃ z : F.obj I ⟶ b.B I, ∀ {J} (s : I ⊆ J) {T}, Tiny T.toAster →
      ∀ (d : t.At J T) {c : t.Cell J}, k.Reads T.toAster (k.region c) m →
        z ≫ b.send s ≫ b.gauge d m ≫ b.tile d c =
          F.map (homOfLE s) ≫ b.v.proj d ≫ b.tile d c := by
  obtain rfl|hI := I.eq_empty_or_nonempty
  · exact ⟨0,fun {_} _ _ _ _ _ _ => b.v.empty.eq_of_src _ _⟩
  have : scale.NeBot := by
    constructor
    intro e
    have h : ∀ᶠ _ in scale, False := by rw [e]; simp
    rw [eventually_curry_iff] at h
    exact h.exists.choose_spec.exists.choose_spec
  choose x hx using b.approx_converges hI m
  have coh : Coherent x := by
    intro i j h
    obtain ⟨p,hi,hj⟩ := ((hx i).and (hx j)).exists
    rw [← hi, ← hj, Category.assoc, b.π_drop I h]
  refine ⟨b.lift x coh,fun {J} s T tiny d c rd => ?_⟩
  obtain ⟨p,e,h⟩ := ((hx (L.deep T)).and (b.approx_spec hI s tiny d rd)).exists
  rw [← h,b.gauge_at_assoc d m le_rfl, send_π_assoc,
    lift_π_assoc, ← e, Category.assoc]

end Approximation

/-- Read the lifted value. -/
def read (I) (m : ι → ℤ) : F.obj I ⟶ b.B I :=
  (b.read_exists I m).choose

@[reassoc]
lemma read_spec (tiny : Tiny S.toAster) (a : t.At I S) {c : t.Cell I}
    (rd : k.Reads S.toAster (k.region c) m) :
    b.read I m ≫ b.gauge a m ≫ b.tile a c = b.v.proj a ≫ b.tile a c := by
  simpa [send_refl,read] using
    (b.read_exists I m).choose_spec Finset.Subset.rfl tiny a rd

@[reassoc]
lemma read_send (s : I ⊆ J) (m) :
    b.read I m ≫ b.send s = F.map (homOfLE s) ≫ b.read J m := by
  obtain rfl|hI := I.eq_empty_or_nonempty
  · exact b.v.empty.eq_of_src _ _
  refine b.gauge_detect (hI.mono s) m (fun T tiny d c rd => ?_)
  rw [Category.assoc,Category.assoc,b.read_spec tiny d rd]
  exact (b.read_exists I m).choose_spec s tiny d rd

@[reassoc]
lemma read_shift {w} (e : t.Shift I m m' w) :
    b.read I m ≫ b.rot I w = b.read I m' := by
  obtain rfl|hI := I.eq_empty_or_nonempty
  · exact b.v.empty.eq_of_src _ _
  refine b.gauge_detect hI m' (fun T tiny d c rd => ?_)
  rw [Category.assoc,b.rot_gauge_assoc d e,b.read_spec tiny d rd,
    b.read_spec tiny d (e.symm.reads d rd)]

lemma read_ext {X : C} {f g : X ⟶ F.obj I}
    (h : ∀ m, f ≫ b.read I m = g ≫ b.read I m) : f = g := by
  refine b.v.detect _ _ fun S tiny a => (b.P.star S).detect a.sub fun c => ?_
  obtain ⟨m,rd⟩ := a.exists_reads c
  rw [Category.assoc,Category.assoc]
  change f ≫ _ ≫ b.tile a c = g ≫ _ ≫ b.tile a c
  rw [← b.read_spec tiny a rd, ← Category.assoc,h,Category.assoc]

@[reassoc]
lemma Op.read_act {b : Book L t F} (o : b.Op) (I m) :
    b.read I m ≫ o.act I = o.β.app I ≫ b.read I m := by
  obtain rfl|hI := I.eq_empty_or_nonempty
  · exact b.v.empty.eq_of_src _ _
  refine b.gauge_detect hI m (fun T tiny d c rd => ?_)
  have e : b.tile d c ≫ o.α.star T = o.α.star T ≫ b.tile d c :=
    o.page.star T _ _ c
  rw [Category.assoc,Category.assoc,b.read_spec tiny d rd,o.act_gauge_assoc,← e,
    b.read_spec_assoc tiny d rd,o.face_assoc,e]

/-! ## Writing a formal face from a lifted family -/

variable {X : C}

/-- Index law for a lifted family. -/
def Translates (x : (ι → ℤ) → (X ⟶ b.B I)) : Prop :=
  ∀ ⦃m m' w⦄, t.Shift I m m' w → x m ≫ b.rot I w = x m'

private def enter (x : (ι → ℤ) → (X ⟶ b.B I)) (a : t.At I S) :=
  ∑ c, let m := (a.exists_reads c).choose
       x m ≫ b.gauge a m ≫ b.tile a c

variable {x : (ι → ℤ) → (X ⟶ b.B I)}

@[reassoc]
private lemma enter_spec (h : b.Translates x) (a : t.At I S) {c : t.Cell I}
    (rd : k.Reads S.toAster (k.region c) m) :
    b.enter x a ≫ b.tile a c = x m ≫ b.gauge a m ≫ b.tile a c := by
  by_cases hh : k.Hits S.toAster (k.region c)
  · have e := Track.shift_of_reads a hh rd (a.exists_reads c).choose_spec
    unfold enter
    rw [Preadditive.sum_comp,Finset.sum_eq_single c]
    · rw [Category.assoc,Category.assoc,(b.P.star S).idem,
        ← h e,Category.assoc,b.rot_gauge_assoc a e]
    · intro c' _ ne
      rw [Category.assoc,Category.assoc,(b.P.star S).disjoint _ ne,comp_zero,comp_zero]
    · simp
  · simp [tile,b.P.vanish S a.sub c hh]

private lemma enter_step (h : b.Translates x) (a : t.At I S) (d : t.At I T)
    (r : L.admits S T) :
    b.enter x a ≫ L.step r = b.enter x d := by
  refine (b.P.star T).detect d.sub (fun c => ?_)
  by_cases hh : k.Hits T.toAster (k.region c)
  · obtain ⟨y,hy,m,g⟩ := hh
    have src := a.reads_of hy (g.of_le (L.turn r).le)
    have tgt := d.reads_of hy g
    change _ ≫ b.tile d c = _ ≫ b.tile d c
    rw [Category.assoc, ← b.tile_step_same a d r c,b.enter_spec_assoc h a src,
      tile_step_same,b.gauge_step Finset.Subset.rfl a d r tgt,
      send_refl,Category.id_comp,b.enter_spec h d tgt]
  · rw [b.P.vanish T d.sub c hh, comp_zero, comp_zero]

theorem write_family (hI : I.Nonempty) (h : b.Translates x) :
    ∃ f : X ⟶ F.obj I, ∀ m, f ≫ b.read I m = x m := by
  obtain ⟨f,hf⟩ := b.v.lift (fun _ a => b.enter x a) (fun _ _ => b.enter_step h)
  refine ⟨f,fun m => b.gauge_detect hI m fun S tiny a c rd => ?_⟩
  rw [Category.assoc,b.read_spec tiny a rd, ← Category.assoc,hf,b.enter_spec h a rd]

end Book

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
