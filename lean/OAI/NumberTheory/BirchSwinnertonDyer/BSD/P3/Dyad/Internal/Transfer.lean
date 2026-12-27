module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Volume

/-!
# Strict short exact sequences

Compatibility of measures, packaged as a defect in the SES. We
use slightly more flexible lifted families than just the strictly
scale-separated ones: the fiber must be accurate to one step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

section

variable {X Y Z : Space G P} {c d : Width}
  {f : X ⟶ Y} {g : Y ⟶ Z}

structure Stretch (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : Strip X c) (B : Strip Y c) (C : Strip Z c) : Prop where
  left : Belt A
  middle : Belt B
  right : Belt C
  lift : ∃ U, Shape U ∧ push g U = C ∧ B = U + push f A
  fiber {j : Dial G c} {x : X} : f x ∈ B j → x ∈ A j.up

variable {A : Strip X c} {B : Strip Y c} {C : Strip Z c}
  {A' : Strip X d} {B' : Strip Y d} {C' : Strip Z d}

namespace Stretch

theorem projection (s : SeqOK f g) (h : Stretch f g A B C) :
    push g B = C := by
  obtain ⟨U,_,e,b⟩ := h.lift
  rw [b,push_add,e,push_comp,s.zero]
  have hz : push (0 : X ⟶ Z) A = 0 := by
    funext j; ext x
    change (∃ _, _) ↔ x ∈ (0 : Set Z)
    constructor
    · rintro ⟨_,_,rfl⟩; exact Set.mem_zero.mpr rfl
    · rintro (rfl : x = 0)
      exact ⟨_,h.left.zero,rfl⟩
  rw [hz, add_zero]

variable {i : Dial G c} {j : Dial G d} {p q r : Price G}
  (s : SeqOK f g) (h : Stretch f g A B C) (k : Stretch f g A' B' C')

include s h k

theorem lower (lp : Lower (C i) (C' j) p) (lq : Lower (A i) (A' j.up) q)
    (u : Upper (B i) (B' j) r) : p + q ≤ r := by
  obtain ⟨U,hu,e,b⟩ := h.lift
  obtain ⟨_,_,_,m,w⟩ := hu.plot i
  have l : Lower (U i) (g ⁻¹' (C' j)) p := by
    rw [← w]
    exact lp.lift g m (by rw [← e,w]; exact Set.Subset.rfl)
  refine l.product f lq u ?_ ?_ (fun _ _ hx => k.fiber hx)
  · rw [b]; exact fun _ hx _ hy => Set.add_mem_add hx (push_mem _ hy)
  · intro y _ x _ hy
    change g y ∈ C' j
    rw [← k.projection s]
    simpa [s.toRuns.app] using push_mem g hy

open Raw

theorem upper (hh : Above B B') (up : Upper (C i) (C' j) p)
    (uq : Upper (A i.up.up) (A' j) q) : Upper (B i) (B' j) (p + q) := by
  intro L S φ a d
  obtain ⟨E,c,t,v⟩ := up (a.map g)
    (fun x hx => by rw [← h.projection s]; exact push_mem g (d hx))
  obtain ⟨U,hu,e,b⟩ := k.lift
  obtain ⟨M,T,ψ,m,w⟩ := hu.plot j
  let a' := a.mono t
  obtain ⟨V,z,l⟩ := (a'.map g).over (m.map g) (fun x hx => by
    rw [← Set.image_image, w]
    exact (congrFun e j).ge (v hx))
  have vp : Set.MapsTo p1.run V.body E.body := fun _ hx => z.le ⟨_,hx,rfl⟩
  obtain ⟨χ,u,n⟩ := ((a'.pull p1 vp).sub
      (m.pull p2 (fun _ hx => (l _ hx).1))).factor f s.left
    (fun x hx => s.range (by simpa [sub_eq_zero] using (l x hx).2.symm))
  have vu : ∀ x ∈ V.body, ψ (p2.run x) ∈ U j := fun _ hx => w.le ⟨_,(l _ hx).1,rfl⟩
  have vb : U j ⊆ B' j := by
    intro y hy
    rw [b]
    simpa using Set.add_mem_add hy ((k.left.toShape.push f).zero (j := j))
  obtain ⟨F,fc,ft,fv⟩ := uq u (fun x hx => by
    refine h.fiber ?_
    rw [n x hx, sub_eq_add_neg]
    exact hh.neg_right.slide (d (t (vp hx)))
      (k := j) (by simpa using vb (vu x hx)))
  have pass : ∀ x ∈ V.body, x ∈ F.body → φ (p1.run x) ∈ B' j := by
    intro x hx ex
    rw [b]
    simpa [n x hx] using Set.add_mem_add (vu x hx) (push_mem f (fv ex))
  obtain ⟨_,dc,dt,dv⟩ := Upper.descend _ z _ fc pass
  exact ⟨_,(Pack.cost_triangle ..).trans (add_le_add c dc),dt.trans t,dv⟩

theorem compare (x : FiniteSpace X) (y : FiniteSpace Y) (z : FiniteSpace Z)
    (a : Above A A') (b : Above B B') (d : Above C C') :
    vol B - (vol C + vol A) = vol B' - (vol C' + vol A') := by
  rw [sub_eq_sub_iff_sub_eq_sub, add_sub_add_comm]
  have r := vol_difference y b k.middle
  have p := vol_difference z d k.right
  have q := vol_difference x a k.left
  apply le_antisymm
  · obtain ⟨_,m,l⟩ := r.1
    obtain ⟨_,n,u⟩ := p.2
    obtain ⟨_,o,v⟩ := q.2
    exact m.mono (n.add o.up₁.up₁) fun i j =>
      (l i j).le (h.upper s k b (u i j) (v _ _))
  · obtain ⟨_,m,u⟩ := r.2
    obtain ⟨_,n,l⟩ := p.1
    obtain ⟨_,o,l'⟩ := q.1
    exact (n.add o.up₂).mono m fun i j =>
      h.lower s k (l i j) (l' _ _) (u i j)

end Stretch

theorem SeqOK.stretch (s : SeqOK f g) {a : ℝ} (h : Buffer A a)
    (k : Belt B) (t : Fits B a) :
    Stretch f g A (B + push f A) (push g B) where
  left := h.belt
  middle := k.add (h.toShape.push f)
  right := k.push s.right
  lift := ⟨_,k.toShape,rfl,rfl⟩
  fiber := by
    rintro _ x ⟨_,hb,_,⟨y,hy,rfl⟩,e⟩
    have : Level a (x-y) := s.left (by rw [map_sub,← e,add_sub_cancel_right]; exact t hb)
    simpa using h.slide hy this

theorem SeqOK.low (s : SeqOK f g) (x : FiniteSpace X) (y : FiniteSpace Y)
    (a : ℝ) : ∃ (A : Strip X narrow), ∃ B C,
      Stretch f g A B C ∧ Fits A a ∧ Fits B a ∧ Fits C a := by
  obtain ⟨_,h,t⟩ := x.low narrow a
  obtain ⟨b,bf⟩ := h.buffer
  obtain ⟨_,k,u⟩ := y.low narrow (min a b)
  exact ⟨_,_,_, s.stretch bf k (u.mono (min_le_right ..)), t,
    (u.mono (min_le_left ..)).add (t.push f), (u.mono (min_le_left ..)).push g⟩

def defect (f : X ⟶ Y) (g : Y ⟶ Z) :=
  Classical.epsilon (fun r => ∀ {c} {A : Strip X c} {B C},
    Stretch f g A B C → r = vol B - (vol C + vol A))

private theorem common (h : Stretch f g A B C) :
    ∃ a, Buffer A a ∧ Buffer B a ∧ Buffer C a :=
  let ⟨a,t⟩ := h.left.buffer
  let ⟨b,u⟩ := h.middle.buffer
  let ⟨d,v⟩ := h.right.buffer
  ⟨min a (min b d),t.mono (by simp),u.mono (by simp),v.mono (by simp)⟩

theorem defect_eq (s : SeqOK f g) (x : FiniteSpace X) (y : FiniteSpace Y) (z : FiniteSpace Z)
    (h : Stretch f g A B C) :
    defect f g = vol B - (vol C + vol A) := by
  let P (r) := ∀ {c} {A : Strip X c} {B C}, Stretch f g A B C → r = vol B - (vol C + vol A)
  have e : P (defect f g) := by
    apply Classical.epsilon_spec
    refine ⟨vol B - (vol C + vol A),fun k => ?_⟩
    obtain ⟨a,p,q,r⟩ := common h
    obtain ⟨b,d,e,t⟩ := common k
    obtain ⟨_,_,_,l,u,v,w⟩ := s.low x y (min a b)
    exact (h.compare s l x y z ⟨_,p.mono (min_le_left ..),u⟩
      ⟨_,q.mono (min_le_left ..),v⟩ ⟨_,r.mono (min_le_left ..),w⟩).trans
      (k.compare s l x y z ⟨_,d.mono (min_le_right ..),u⟩
        ⟨_,e.mono (min_le_right ..),v⟩ ⟨_,t.mono (min_le_right ..),w⟩).symm
  exact e h

theorem moderate_defect (s : SeqOK f g) (x : FiniteSpace X) (y : FiniteSpace Y)
    (z : FiniteSpace Z) : Moderate (defect f g) := by
  obtain ⟨_,_,_,h,_⟩ := s.low x y 0
  rw [defect_eq s x y z h]
  exact (moderate_vol y h.middle).sub ((moderate_vol z h.right).add (moderate_vol x h.left))

variable {X' Y' Z' : Space G P} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}

theorem defect_naturality (s : SeqOK f g) (t : SeqOK f' g')
    (x : FiniteSpace X) (y : FiniteSpace Y) (z : FiniteSpace Z)
    (a : X ⟶ X') (b : Y ⟶ Y') (r : Z ⟶ Z')
    [IsIso a] [IsIso b] [IsIso r] (h : f ≫ b = a ≫ f') (k : g ≫ r = b ≫ g') :
    defect f' g' - defect f g = glog b - (glog r + glog a) := by
  obtain ⟨A,m⟩ := x.high narrow 0
  obtain ⟨B,n,u⟩ := y.low narrow 0
  have l := s.stretch m n u
  have v : Stretch f' g' (push a A) (push b (B + push f A)) (push r (push g B)) := by
    rw [push_add,push_comp,push_comp,h,k,← push_comp,← push_comp]
    exact t.stretch (m.push (covers_iso _)) (n.push (covers_iso _)) (u.push _)
  rw [defect_eq s x y z l,defect_eq t (x.iso a) (y.iso b) (z.iso r) v,
    glog_eq y b l.middle,glog_eq z r l.right,glog_eq x a l.left]
  abel

end

/-! ## Two filtrations
    D --i--> C --p--> E
    j        k        l
    ↓        ↓        ↓
    B --f--> A --g--> F
    q        r        s
    ↓        ↓        ↓
    M --u--> N --v--> O

Simultaneous lifted families. -/

section

variable {A B C D E F M N O : Space G P}
  {i : D ⟶ C} {p : C ⟶ E} {f : B ⟶ A} {g : A ⟶ F}
  {j : D ⟶ B} {k : C ⟶ A} {l : E ⟶ F}
  {q : B ⟶ M} {r : A ⟶ N} {s : F ⟶ O}
  {u : M ⟶ N} {v : N ⟶ O}

private theorem cross (t : SeqOK i p) (m : SeqOK f g) (n : Reflects l)
    (nw : i ≫ k = j ≫ f) (ne : k ≫ g = p ≫ l)
    {α β : ℝ} (le : α ≤ β) {w : Width}
    {a : Strip A w} {b : Strip B w} {c : Strip C w} {d : Strip D w}
    (ha : Belt a) (fa : Fits a α)
    (hb : Buffer b α) (hc : Shape c) (fc : Fits c β) (hd : Buffer d β) :
    Stretch f g (b + push j d) (a + push k c + push f (b + push j d))
      (push g a + push l (push p c)) := by
  rw [push_comp, ← ne, ← push_comp, ← push_add]
  have left := hb.belt.add (hd.toShape.push j)
  have h := ha.add (hc.push k)
  refine ⟨left,h.add (left.toShape.push f),h.push m.right,⟨_,h.toShape,rfl,rfl⟩,?_⟩
  rintro z x ⟨_,⟨y,ay,_,⟨w,cw,rfl⟩,rfl⟩,_,⟨_,⟨b₀,bb,_,⟨d₀,dd,rfl⟩,rfl⟩,rfl⟩,e⟩
  dsimp only at e
  have aa : Level α (p w) := by
    have ee := congrArg g e
    rw [map_add,m.toRuns.app,m.toRuns.app,add_zero,map_add,add_eq_zero_iff_neg_eq] at ee
    refine n ?_
    rw [← comp_app,← ne, comp_app, ← ee]
    exact ((fa ay).map g).neg
  obtain ⟨w',aw,eq⟩ := t.right aa
  obtain ⟨v,bv,dv⟩ := t.fill ((fc cw).sub (aw.mono le)) (by rw [map_sub,eq,sub_self])
  have eh : f (x - (b₀ + j (d₀+v))) = y + k w' := by
    rw [map_sub,← e,map_add j,← add_assoc _ _ (j v),map_add f _ (j v),
      ← comp_app j f v, ← nw, comp_app,dv,map_sub]
    abel
  have lv := m.left (eh.symm ▸ (fa ay).add (aw.map k))
  have hx := hb.slide bb lv
  exact ⟨_,hx,_,⟨_,hd.slide dd bv,rfl⟩,by dsimp only; abel⟩

theorem defect_interchange
    (ha : FiniteSpace A) (hb : FiniteSpace B) (hc : FiniteSpace C)
    (hd : FiniteSpace D) (he : FiniteSpace E) (hf : FiniteSpace F)
    (hm : FiniteSpace M) (hn : FiniteSpace N) (ho : FiniteSpace O)
    (t : SeqOK i p) (h : SeqOK f g) (b : SeqOK u v)
    (w : SeqOK j q) (m : SeqOK k r) (n : SeqOK l s)
    (nw : i ≫ k = j ≫ f) (ne : k ≫ g = p ≫ l)
    (sw : f ≫ r = q ≫ u) (se : r ≫ v = g ≫ s) :
    defect f g + defect j q + defect l s =
      defect k r + defect i p + defect u v := by
  obtain ⟨a,x,fa⟩ := ha.low narrow 0
  obtain ⟨y,by'⟩ := hb.high narrow 0
  obtain ⟨z,bz⟩ := hc.high narrow 0
  obtain ⟨β,le,fy,fz⟩ : ∃ β, 0 ≤ β ∧ Fits y β ∧ Fits z β :=
    let ⟨_,fy⟩ := by'.fits; let ⟨_,fz⟩ := bz.fits
    ⟨max 0 (max _ _), le_max_left .., fy.mono ((le_max_left ..).trans (le_max_right ..)),
      fz.mono ((le_max_right ..).trans (le_max_right ..))⟩
  obtain ⟨d,bd⟩ := hd.high narrow β
  rw [defect_eq h hb ha hf (cross t h n.left nw ne le x fa by' bz.toShape fz bd),
      defect_eq m hc ha hn (cross w m b.left nw.symm sw le x fa bz by'.toShape fy bd),
      defect_eq t hd hc he (t.stretch bd bz.belt fz),
      defect_eq w hd hb hm (w.stretch bd by'.belt fy),
      defect_eq n he hf ho (n.stretch (bz.push t.right) (x.push h.right) (fa.push _)),
      defect_eq b hm hn ho (b.stretch (by'.push w.right) (x.push m.right) (fa.push _))]
  have center : a + push k z + push f (y + push j d) =
      a + push f y + push k (z + push i d) := by
    rw [push_add,push_add,push_comp,push_comp,nw]
    ac_rfl
  have corner : push v (push r a) = push s (push g a) := by
    rw [push_comp,push_comp,se]
  rw [center,corner]
  abel

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
