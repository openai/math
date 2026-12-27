module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Fast

/-!
# Motion in scopes

Package slides into a calculus allowing ambient composition and
disjoint-support tensoring, including bending wires.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C}


open Motion Log
variable {R : Ray W} {X Y Z U : Deck W} {s t u v l r d e k : Scope}

lemma Split.gap (h : Split s t u) (j : Split l r v)
    (hs : s ⊆ l) (ht : t ⊆ r) :
    (l \ s) ∪ (r \ t) = v \ u := by
  rw [← h.union, ← j.union]
  ext x
  have : x ∈ s → x ∈ l := fun hx => hs hx
  have : x ∈ t → x ∈ r := fun hx => ht hx
  have : x ∈ l → x ∈ r → False := fun h => Finset.disjoint_left.mp j.disjoint h
  simp only [Finset.mem_union,Finset.mem_sdiff]
  tauto

lemma Split.sub (h : Split s t u) (hs : s ⊆ v) (ht : t ⊆ v) : u ⊆ v :=
  h.union ▸ Finset.union_subset hs ht

namespace Chamber
variable (D : Chamber W Place.cost)

abbrev hue (R : Ray W) (s : Scope) (X : Deck W) :=
  Color R (D.region s) X

abbrev pearl (R : Ray W) : D.hue R ∅ 1 :=
  white R _

abbrev mix (p : Split s t u) (a : D.hue R s X) (b : D.hue R t Y) : D.hue R u (X*Y) :=
  blend (D.joint p) a b

lemma growth (h : s ⊆ t) : D.region s ≤ D.region t := D.mono h

abbrev mist (h : s ⊆ t) : Fog (D.region t) :=
  ⟨D.p s,fun i => D.mono h (D.mem _ i), D.idem _, D.weight _⟩

/-- Projected inclusion of a color along a scope increase. -/
def swell (h : s ⊆ t) (a : D.hue R s X) : D.hue R t X :=
  shade (D.mist (show t \ s ⊆ t from Finset.sdiff_subset))
    (bleach (D.growth h) a)

lemma swell_id (a : D.hue R s X) : D.swell Finset.Subset.rfl a = a := by
  rw [swell,bleach_id]
  apply shade_id
  intro i
  change D.p (s \ s) i = 1
  rw [Finset.sdiff_self,D.empty]

lemma swell_pearl (R : Ray W) (s : Scope) :
    D.swell (Finset.empty_subset s) (D.pearl R) = shade (D.vac s) (white R _) := by
  unfold pearl swell
  rw [bleach_white]
  congr 1
  ext i
  change D.p (s \ ∅) i = D.p s i
  rw [Finset.sdiff_empty]

lemma swell_swell (h : s ⊆ t) (g : t ⊆ u) (a : D.hue R s X) :
    D.swell g (D.swell h a) = D.swell (h.trans g) a := by
  unfold swell
  rw [bleach_shade (D.mist (show t \ s ⊆ t from Finset.sdiff_subset))
    (D.mist (show t \ s ⊆ u from Finset.sdiff_subset.trans g))
    (fun _ => rfl),bleach_bleach]
  apply shade_shade
  intro i
  change D.p (t \ s) i * D.p (u \ t) i = D.p (u \ s) i
  rw [← D.union, Finset.union_comm]
  exact congrArg (fun x => D.p x i) (sdiff_sup_sdiff_cancel g h)

lemma swell_mix (p : Split s t u) (j : Split l r v)
    (m : s ⊆ l) (n : t ⊆ r) (h : u ⊆ v)
    (a : D.hue R s X) (b : D.hue R t Y) :
    D.swell h (D.mix p a b) = D.mix j (D.swell m a) (D.swell n b) := by
  unfold swell mix
  rw [bleach_blend (D.joint p) (D.joint j) (D.growth m) (D.growth n)]
  refine (blend_shade _ _ _ _ (fun i => ?_) _ _).symm
  change D.p (l \ s) i * D.p (r \ t) i = D.p (v \ u) i
  rw [← D.union,p.gap j m n]

lemma swell_right (p : Split s t u) (a : D.hue R s X) :
    Fast (D.mix p a (D.swell (Finset.empty_subset t) (D.pearl R))) (D.swell p.left a)
      (fun _ => Equiv.prodPUnit _) := by
  have e := (right_fast (D.joint p) a).shade
    (D.mist (show u \ s ⊆ u from Finset.sdiff_subset))
  erw [← blend_shade (D.joint p) (D.mist (Finset.empty_subset s)) (D.vac t) _
    (fun i => by
      change D.p ∅ i * D.p t i = D.p (u \ s) i
      rw [D.empty,one_mul,p.sdiff]),
    shade_id (D.mist (Finset.empty_subset s)) a D.empty] at e
  rw [swell_pearl]
  exact e

lemma fast_right (a : D.hue R s X) :
    Fast (D.mix (.unit s) a (D.pearl R)) a (fun _ => Equiv.prodPUnit _) := by
  have e := right_fast (D.joint (.unit s)) a
  rw [bleach_id] at e
  exact e

lemma fast_left (a : D.hue R s X) :
    Fast (D.mix (Split.unit s).swap (D.pearl R) a) a (fun _ => Equiv.punitProd _) := by
  have e := left_fast (D.joint (Split.unit s).swap) a
  rw [bleach_id] at e
  exact e

variable [CostLinear ℝ C]

lemma tint_pearl (w : D.Wires R) (h : s ⊆ aux) :
    tint (w.wire s h) = D.swell (Finset.empty_subset s) (D.pearl R) := by
  rw [swell_pearl]
  exact tint_wire (w.inside _ h)

lemma tint_widen (w : D.Wires R) (h : s ⊆ t) (ht : t ⊆ aux)
    {A : PCat (D.base s)} (a : R.On (D.region s) A) :
    tint (w.widen h ht a) = D.swell h (tint a) := by
  let v := w.wire (t \ s) (Finset.sdiff_subset.trans ht)
  have f := D.swell_right (.of_subset h) (tint a)
  erw [← D.tint_pearl w (Finset.sdiff_subset.trans ht)] at f
  exact (tint_relabel (R.square_extend (D.adds (.of_subset h)) a v)).unique f

omit [CostLinear ℝ C] in
lemma suspends_mix (p : Split s t u) {a : D.hue R s X} {b : D.hue R t Y}
    (ha : Suspends (D.vac s) a) (hb : Suspends (D.vac t) b) :
    Suspends (D.vac u) (D.mix p a b) :=
  ha.blend hb _ (D.joinVac p).2

lemma suspends_swell (w : D.Wires R) (h : s ⊆ t) (ht : t ⊆ aux)
    {a : D.hue R s X} (ha : Suspends (D.vac s) a) :
    Suspends (D.vac t) (D.swell h a) := by
  refine (D.suspends_mix (.of_subset h) ha ?_).rename (D.swell_right _ a)
  erw [← D.tint_pearl w (Finset.sdiff_subset.trans ht)]
  exact .wire _

/-- Slide in scope `u` between colors extended from native scopes. -/
structure Rides (u : Scope) (a : D.hue R s X) (b : D.hue R t Y)
    (f : QMat X Y) : Prop where
  src : s ⊆ u
  dst : t ⊆ u
  slides : Slides (D.swell src a) (D.swell dst b) f

namespace Rides

variable {D} {a : D.hue R s X} {b : D.hue R t Y} {c : D.hue R l Z}
  {f g : QMat X Y}

lemma of_slides {b : D.hue R s Y} (h : Slides a b f) : D.Rides s a b f :=
  ⟨by rfl,by rfl,by rw [swell_id,swell_id]; exact h⟩

lemma grow (h : D.Rides u a b f) (j : u ⊆ v) : D.Rides v a b f := by
  refine ⟨h.src.trans j,h.dst.trans j,?_⟩
  rw [← D.swell_swell h.src j, ← D.swell_swell h.dst j]
  exact h.slides.frame (D.joint (.of_subset j)) _
    (D.swell_right (.of_subset j) _) (D.swell_right (.of_subset j) _)

lemma one (a : D.hue R s X) : D.Rides s a a 1 :=
  of_slides (.one _)

lemma sub (hf : D.Rides u a b f) (hg : D.Rides u a b g) : D.Rides u a b (f-g) :=
  ⟨hf.src,hf.dst,hf.slides.sub hg.slides⟩

lemma mul {g : QMat Y Z} (hg : D.Rides u b c g) (hf : D.Rides u a b f) : D.Rides u a c (g*f) :=
  ⟨hf.src,hg.dst,hg.slides.mul hf.slides⟩

lemma tensor {w : D.hue R r U} {g : QMat Z U}
    (hf : D.Rides u a b f) (hg : D.Rides v c w g)
    (p : Split s l d) (q : Split t r e)
    (j : Disjoint u v) (hu : u ⊆ k) (hv : v ⊆ k) :
    D.Rides k (D.mix p a c) (D.mix q b w) (f.tensor g) := by
  let h := Split.of_disjoint j
  refine grow ⟨p.sub (hf.src.trans h.left) (hg.src.trans h.right),
    q.sub (hf.dst.trans h.left) (hg.dst.trans h.right),?_⟩ (h.sub hu hv)
  rw [D.swell_mix p h hf.src hg.src,D.swell_mix q h hf.dst hg.dst]
  exact hf.slides.tensor _ hg.slides

lemma first (hf : D.Rides u a b f) (c : D.hue R l Z)
    (p : Split s l d) (q : Split t l e)
    (j : Disjoint u l) (hu : u ⊆ k) (hl : l ⊆ k) :
    D.Rides k (D.mix p a c) (D.mix q b c) (f.first Z) :=
  hf.tensor (one c) p q j hu hl

lemma second (hf : D.Rides u a b f) (c : D.hue R l Z)
    (p : Split l s d) (q : Split l t e)
    (j : Disjoint l u) (hl : l ⊆ k) (hu : u ⊆ k) :
    D.Rides k (D.mix p c a) (D.mix q c b) (f.second Z) :=
  (one c).tensor hf p q j hl hu

section
variable (p : Split s t d) (q : Split t l e)
  (m : Split d l v) (n : Split s e v)
include m n

lemma turn {f : QMat Y X} {g : QMat Z Y}
    (hf : D.Rides d (D.pearl R) (D.mix p a b) f.column)
    (hg : D.Rides e (D.mix q b c) (D.pearl R) g.row) :
    D.Rides v c a (f.rev g) := by
  rw [← QMat.turn_regular f g]
  have L := (of_slides (D.fast_left c).symm.slides).grow m.right
  have R' := (of_slides (D.fast_right a).slides).grow n.left
  have F := hf.first c (Split.unit _).swap m m.disjoint m.left m.right
  have G := hg.second a n (.unit _) n.disjoint n.left n.right
  have A := of_slides (assoc_fast (D.joint p) (D.joint m) (D.joint q)
    (D.joint n) a b c).slides
  exact ((R'.mul G).mul A).mul (F.mul L)

omit m n in
lemma opposite {f : QMat Y X} {g : QMat Z Y}
    (hf : D.Rides u (D.mix p a b) (D.pearl R) f.row)
    (hg : D.Rides e (D.pearl R) (D.mix q b c) g.column)
    (j : Disjoint u l) (hu : u ⊆ k) (hl : l ⊆ k) :
    D.Rides k a c (f*g).t := by
  rw [← QMat.turn_other f g]
  let M := Split.of_disjoint (j.mono_left hf.src)
  have N : Split s e (d∪l) :=
    ⟨by rw [← q.union]
        exact Finset.disjoint_union_right.mpr
           ⟨p.disjoint,M.disjoint.mono_left p.left⟩,
     by rw [← q.union,← Finset.union_assoc,p.union]⟩
  have h := M.sub (hf.src.trans hu) hl
  have L := (of_slides (D.fast_left c).slides).grow hl
  have R' := (of_slides (D.fast_right a).symm.slides).grow (N.left.trans h)
  have F := hf.first c M (Split.unit _).swap j hu hl
  have G := hg.second a (.unit _) N N.disjoint (N.left.trans h) (N.right.trans h)
  have A := (of_slides (assoc_fast (D.joint p) (D.joint M) (D.joint q)
    (D.joint N) a b c).symm.slides).grow h
  exact ((L.mul F).mul A).mul (G.mul R')

end

end Rides

/-! ## Auxiliary motion -/

section
variable (p : Split s t u) (w : D.Wires R) (hu : u ⊆ aux)
  {G : PCat (D.base s)} {H : PCat (D.base t)}
  {a : R.On (D.region s) G} {b : R.On (D.region t) H}

lemma by_co {f} (h : R.Co (D.joint p) a b (w.wire u hu) f) :
    D.Rides u (D.pearl R) (D.mix p (tint a) (tint b)) (view f) := by
  refine ⟨Finset.empty_subset _,by rfl,?_⟩
  rw [D.swell_id, ← D.tint_pearl w hu]
  erw [← view_post_static (D.joint p) (A := (D.region s).plain G)
    (B := (D.region t).plain H) f]
  exact slides_test h

lemma by_ev {f} (h : R.Ev (D.joint p) a b (w.wire u hu) f) :
    D.Rides u (D.mix p (tint a) (tint b)) (D.pearl R) (view f) := by
  refine ⟨by rfl,Finset.empty_subset _,?_⟩
  rw [D.swell_id, ← D.tint_pearl w hu]
  erw [← view_pre_static (D.joint p) (A := (D.region s).plain G)
    (B := (D.region t).plain H) f]
  exact slides_test h

end

namespace Fleet

variable {D} {K : ℤ} {F : D.Fleet K} {w : D.Wires R}

namespace Race
variable (A : F.Race w)

abbrev light (q n) := tint (A.act q n)

lemma by_post (q r : Fresh) (h : Crosses q r) (n) :
    D.Rides (pair (.made q) (.made r)) (A.light q n) (A.light r n) (view (F.sendPost q r n)) := by
  refine ⟨pairL ..,pairR ..,?_⟩
  have k := slides_test (A.safe q r h n)
  rw [D.tint_widen,D.tint_widen] at k
  exact k

end Race

structure Lights (F : D.Fleet K) (T : ∀ j, F.Link j) (w : D.Wires R) where
  race : F.Race w
  glow (j) : race.Safe j (T j)

namespace Lights

variable {T : ∀ j, F.Link j} (A : Lights F T w)

def B (i n) : D.hue R (VB i) ((F.hull T).B i n) := A.race.light (.b i) n
def C' (i n) : D.hue R (VC i) ((F.hull T).A i n) := A.race.light (.c i) n
def L (i n) : D.hue R (VL i) ((F.hull T).L i n) := tint ((A.glow i).some.act n)

variable (i : Tri) (b : Lane) (n : ℤ)

def BL := D.mix (splitBL i) (A.B i n) (A.L i n)

lemma η :
    D.Rides (VBL i) (D.pearl R) (A.BL i n) ((F.trade T).η i n).column := by
  have r := D.by_co (splitBL i) w ((splitBL_C i).left.trans (aux_triple i))
    ((A.glow i).some.co n)
  erw [(T i).view_η] at r
  exact r

lemma ev :
    D.Rides (VLC i) (D.mix (splitLC i) (A.L i n) (A.C' i n))
      (D.pearl R) ((F.trade T).e i n).row := by
  have r := D.by_ev (splitLC i) w ((splitB_LC i).right.trans (aux_triple i))
    ((A.glow i).some.ev n)
  erw [(T i).view_e] at r
  exact r

section
variable {i} {j : Tri}

lemma over (h : i ≠ j) :
    D.Rides (highZone i j) (A.B i n) (A.B j n) ((F.trade T).over i j n) :=
  A.race.by_post _ _ (.bb h) n

lemma under (h : i ≠ j) :
    D.Rides (lowZone i j) (A.L i n) (A.L j n) ((F.trade T).under i j n).t := by
  have v : VLC i ⊆ midZone i j := Finset.subset_union_left
  have l : pair (.b j) (.c i) ⊆ midZone i j :=
    pair_sub Finset.subset_union_right ((splitLC i).right.trans v)
  have d : Disjoint (VL i) (pair (.b j) (.c i)) := by
    rw [pair_union]
    exact Finset.disjoint_union_right.mpr
      ⟨(strays h).mono (trL _) (trB _), (splitLC i).disjoint⟩
  let p := Split.of_disjoint (d.mono_right (pairL ..))
  have r : D.Rides _ (A.B j n) (A.C' i n) ((F.trade T).direct i j n) :=
    A.race.by_post _ _ (.bc h.symm) n
  have e := ((A.ev i n).grow v).mul (r.second (A.L i n)
    p (splitLC i) d ((splitLC i).left.trans v) l)
  rw [QMat.row_second] at e
  exact Rides.opposite p (splitBL j) e (A.η j n)
    ((midZone_LC h).mono_right (splitLC j).left)
    midZone_low ((splitBL j).right.trans Finset.subset_union_right)

lemma cross (d : i ≠ j) :
    D.Rides aux (A.BL i n) (A.BL j n) ((F.trade T).cross i j n) := by
  have h := A.under n d
  let p := Split.of_disjoint ((lowZone_B d).mono_right h.dst)
  have o := (A.over n d).first (A.L j n) p (splitBL j)
    ((highZone_LC d).mono_right (splitLC j).left)
    (highZone_aux i j) ((trL j).trans (aux_triple j))
  rw [Trade.cross, ← QMat.first_second]
  exact o.mul (h.second (A.B i n) (splitBL i) p (lowZone_B d)
    ((trB i).trans (aux_triple i)) (lowZone_aux i j))

end

lemma step :
    D.Rides aux (A.BL i n) (A.BL (dest i b) n) ((F.trade T).step i b n) := by
  cases b
  · exact A.cross n (ne_earlier i)
  · exact A.cross n (ne_later i)
  · exact (A.cross n (earlier_lt_later i).ne).mul (A.cross n (ne_earlier i))

def paint (x : Grade (Vertex K)) : D.hue R aux ((F.hull T).pane K x) :=
  D.swell ((splitBL_C x.1).left.trans (aux_triple x.1)) (A.BL x.1 x.2)

def all : D.hue R aux ((F.hull T).deck K) :=
  palette _ A.paint

lemma span : Slides A.all A.all ((F.trade T).span K b) :=
  .sum fun i => .sum fun x =>
    (Slides.inj _ A.paint _).mul
      ((A.step i b x).slides.mul (.proj _ A.paint (i,x)))

lemma sail : Slides A.all A.all ((F.trade T).sail K) :=
  ((A.span .first).add (A.span .last)).sub (A.span .both)

lemma column :
    Slides (tint (w.wire aux Finset.Subset.rfl)) A.all ((F.trade T).column K) := by
  rw [D.tint_pearl,Trade.column]
  exact .sum fun a =>
    (Slides.inj _ A.paint (0,a)).mul
      ((A.η 0 a).grow ((splitBL_C 0).left.trans (aux_triple 0))).slides

lemma suspends (h : ∀ j, F.Sunk j (T j)) : Suspends (D.vac aux) A.all :=
  .palette _ _ fun _ =>
    D.suspends_swell w _ Finset.Subset.rfl (D.suspends_mix (splitBL _)
      (.native _ (F.nailed _ _)) (.native _ (h _ _)))

lemma tracks {b : ℝ} {x : ℂ} {G : EdgeKit W (Cab b)}
    {w : D.Wires (activeRay x G)} (A : Lights F T w)
    (h : ∀ j, F.Sunk j (T j)) {z r : ℂ} (disk : WithinPlot x z r) (k : ℕ) :
    Tracks G (testBase _) (testMatrix (F.chartCorner T) (F.startCorner T) (D.p aux)
      b z r k) := by
  have j : (D.region aux).Joint (D.region ∅) ⊤ :=
    ⟨le_top,le_top,(D.joint (.unit aux)).comm⟩
  obtain ⟨_,s,rs⟩ := A.sail.clip (A.suspends h) (A.suspends h) (F.chart_rep T _)
  obtain ⟨_,c,rc⟩ := A.column.clip (.wire _) (A.suspends h) (F.start_rep T _)
  exact Slides.tracks j (w.inside aux Finset.Subset.rfl) s c rs rc disk k

end Lights

variable (F) (T : ∀ j, F.Link j)

private lemma ride_plot (hs : ∀ j, F.Sunk j (T j)) (t : ℝ) (G : EdgeKit W (Cab t))
    {x c r} (p : WithinPlot x c r) (h : F.Runs T (activeRay x G)) (k : ℕ) :
    Tracks G (testBase _) (testMatrix (F.chartCorner T) (F.startCorner T) (D.p aux)
      t c r k) := by
  obtain ⟨w,a,e⟩ := h
  exact Lights.tracks (T := T) ⟨a,e⟩ hs p k

/-- Transport test for the finite global matrix. -/
lemma walks (hs : ∀ j, F.Sunk j (T j)) (t : ℝ) (G : EdgeKit W (Cab t))
    (h : ∀ x, F.Runs T (activeRay x G)) :
    Walks G (F.chartCorner T) (F.startCorner T) (D.p aux) := by
  intro c r k
  -- On disks in the untranslated chart use it, otherwise translate.
  by_cases direct : WithinPlot 0 c r
  · exact ride_plot F T hs t G direct (h 0) k
  · obtain ⟨x,p⟩ := exists_plot c r
    exact ride_plot F T hs t G p (h x) k

end Fleet
end Chamber
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
