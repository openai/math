module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Rich
public import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Signature
import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Enlarge
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer

/-!
# Rich pages induce hulls

We may mark any desired visible cut on an enlarged page. Back
substitution approximates identity on the old names (on small
sets simultaneously); the new mark goes to some old color.
Thus, by using positive tests on the enlarged page:

* colors closed under all operations, also under sequential limits;
* regular colors dense there;
* optima witnessed by colors;
* closure under intervals: on enlarged page add interval bundle
  and mark the display graph; certificate transfers back.

These are precisely the hull conditions.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ink.Page.Rich
open Sheet Filter Topology

variable {X : Type 1} {W : Coh} {R : Page W X}
    {x y : Host X} {u v : W.G.Cut}

local notation "old" => rename Sum.inl
local notation "tag" => label Sum.inl

section
variable {S : Page W (X ⊕ X)}
  (e : S.pull Sum.inl = R)
include e

private theorem src (x) : S.A.bun (old x) = R.A.bun x := by rw [← e,pull_bun]
private theorem top (x) : S.A.top (old x) = R.A.top x := by rw [← e,pull_top]
private theorem mark (x a) :
    S.mark (old x) (tag a) = R.mark x a := by rw [← e,pull_mark]

end

private theorem ps {S : Page W (X ⊕ X)} (b : Back R S) (i) : Pass S (b.tgt i) :=
  b.pass i

variable [W.Core] (h : R.Rich)
include h

private theorem adjoin {U} (bun : W.Bundle U) :
    ∃ (A : W.Anchors (Letter (X ⊕ X))) (y : _), A.bun y = U ∧
      (∀ x, A.bun (old x) = R.A.bun x) ∧
      ∀ z g, W.Visible (A.bun z) g →
        ∃ (S : Page W (X ⊕ X)) (_ : Back R S) (c : _),
          S.pull Sum.inl = R ∧ S.A = A ∧ S.mark z c = g := by
  have := h.nonempty
  let i : X := Classical.ofNonempty
  obtain ⟨A,a,r,k⟩ := R.enlarge (fun _ : X => U) (fun _ => bun)
  obtain ⟨y,t⟩ := r i
  refine ⟨A,y,t,a, fun z g v => ?_⟩
  obtain ⟨S,e,E,m⟩ := k (fun _ _ => g)
  obtain ⟨b⟩ := h.back S (by rw [e]; exact Set.Subset.rfl)
  obtain ⟨c,l⟩ := m z i v
  exact ⟨S,b,c,e,E,l⟩

private theorem add (x) (v : W.Visible (R.A.bun x) u) :
    ∃ (S : Page W (X ⊕ X)) (_ : Back R S) (c : _),
      S.pull Sum.inl = R ∧ S.mark (old x) c = u := by
  obtain ⟨A,_,_,a,k⟩ := adjoin h W.bundle_zero
  obtain ⟨S,b,c,e,_,m⟩ := k (old x) u (by rw [a]; exact v)
  exact ⟨S,b,c,e,m⟩

private theorem sup : u ∈ R.colors x → v ∈ R.colors x → u ⊔ v ∈ R.colors x := by
  rintro ⟨a,rfl⟩ ⟨a',rfl⟩
  obtain ⟨S,b,c,e,m⟩ := add h x ((R.visible x a).sup (R.visible x a'))
  obtain ⟨i,ma,ma',mc⟩ := ((b.mark x a).and ((b.mark x a').and (b.mem x c))).exists
  rw [← ma, ← ma', (ps b i).sup (c := c) (by rw [mark e,mark e,m])]
  exact mc

private theorem inf : u ∈ R.colors x → v ∈ R.colors x → u ⊓ v ∈ R.colors x := by
  rintro ⟨a,rfl⟩ ⟨a',rfl⟩
  obtain ⟨S,b,c,e,m⟩ := add h x ((R.visible x a).inf (R.visible x a'))
  obtain ⟨i,ma,ma',mc⟩ := ((b.mark x a).and ((b.mark x a').and (b.mem x c))).exists
  rw [← ma, ← ma', (ps b i).inf (c := c) (by rw [mark e,mark e,m])]
  exact mc

private theorem right (y) :
    u ∈ R.colors x → u * R.A.top y ∈ R.colors (x*y) := by
  rintro ⟨a,rfl⟩
  obtain ⟨S,b,c,e,m⟩ := add h (x*y) (u := R.mark x a * R.A.top y) (by
    rw [R.A.bun_mul]
    exact (R.visible x a).mul (R.A.bundle y).visible_full)
  obtain ⟨i,ma,my,mc⟩ := ((b.mark x a).and ((b.top y).and (b.mem (x*y) c))).exists
  rw [← ma, ← my, (ps b i).right (b := c) (by rw [mark e,top e,← rename_mul,m]), ← rename_mul]
  exact mc

private theorem map (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) :
    u ∈ R.colors x → (R.A.arr f).map u ∈ R.colors y := by
  induction f using cord_induction with | _ w =>
  rintro ⟨a,rfl⟩
  obtain ⟨S,b,c,e,m⟩ := add h w.tgt ((R.A.integral w.hom).visible_map (R.visible _ a))
  obtain ⟨i,ma,mw,mc⟩ := ((b.mark w.src a).and ((b.arr w).and (b.mem w.tgt c))).exists
  have m' := (ps b i).map (cord Sum.inl w).hom (a := tag a) (b := c)
  rw [mw,← S.pull_arr,e,cord_src,cord_tgt,mark e,m,ma] at m'
  rw [m' rfl]
  exact mc

/-- For any small list of old colors and visible u, get color at least
as regular matching all distances. -/
private theorem match_dist {ι : Type} (vu : W.Visible (R.A.bun x) u)
    (z : ι → W.G.Cut) (mz : ∀ i, z i ∈ R.colors x) :
    ∃ v ∈ R.colors x, (∀ i, dist (z i) v = dist (z i) u) ∧
      (W.Reg (R.A.bun x) u → W.Reg (R.A.bun x) v) := by
  choose a ma using mz
  obtain ⟨S,b,c,e,m⟩ := add h x vu
  obtain ⟨i,ma',t,mc⟩ :=
    ((Pins.eventually_forall fun j => b.mark x (a j)).and ((b.bun x).and (b.mem x c))).exists
  refine ⟨_,mc,fun j => ?_,fun g => ?_⟩
  · calc
      _ = dist (S.mark (old x) (tag (a j))) (S.mark (old x) c) := by
        rw [← ma j, ← ma' j]
        exact (ps b i).dist_eq ..
      _ = _ := by rw [mark e,ma,m]
  · rw [← t]
    exact ((ps b i).reg (by rw [src e,m]; exact g)).1

private theorem closed (x) : IsClosed (R.colors x) := by
  apply isClosed_of_closure_subset
  intro u hu
  have v : W.Visible (R.A.bun x) u :=
    (W.isClosed_visible _).closure_subset_iff.mpr
      (by rintro _ ⟨a,rfl⟩; exact R.visible ..) hu
  obtain ⟨z,m,l⟩ := mem_closure_iff_seq_limit.mp hu
  obtain ⟨u',m',d,_⟩ := match_dist h v z m
  have l' : Tendsto z atTop (𝓝 u') := by
    rw [tendsto_iff_dist_tendsto_zero, funext d]
    exact tendsto_iff_dist_tendsto_zero.mp l
  exact tendsto_nhds_unique l' l ▸ m'

private theorem dense : R.A.DenseIn R.colors := by
  rintro x _ ⟨a,rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u,g,d⟩ := (R.visible x a).exists_dist_lt hε
  obtain ⟨v,m,k,l⟩ := match_dist h g.visible
    (fun _ : Unit => R.mark x a) (fun _ => ⟨a,rfl⟩)
  exact ⟨v,⟨m,l g⟩,(k ()).trans_lt d⟩

private theorem opt (x) {n} (p : Pens (Fin n) W.G.Cut) (t)
    (hp : p.Nonneg) (k : ∀ j, p.tgt j ∈ R.colors x) :
    ∃ u ∈ R.colors x, (W.D (R.A.bun x)).POpt p t u := by
  obtain ⟨w,K⟩ := p
  have o := (R.A.bundle x).good.closedLaw.PHi_opt hp t
  choose a ma using k
  obtain ⟨S,b,c,e,m⟩ := add h x (Reg.visible o.1)
  obtain ⟨i,ma',z,mc⟩ :=
    ((Pins.eventually_forall fun j => b.mark x (a j)).and ((b.bun x).and (b.mem x c))).exists
  have r := (ps b i).opt (old x) c (w := w) (tag ∘ a) t hp
  rw [src e,z,m,
    show S.mark (old x) ∘ (tag ∘ a) = K from funext (fun j => (mark e ..).trans (ma j)),
    show (b.tgt i).mark (old x) ∘ (tag ∘ a) = K from funext (fun j => (ma' j).trans (ma j))] at r
  exact ⟨_,mc,r o⟩

private theorem framed : R.A.Framed R.colors := by
  constructor
  · rintro x _ ⟨a,rfl⟩ r
    obtain ⟨A,y,u,f,k⟩ := adjoin h r.bundle_pre
    obtain ⟨g,d⟩ := Display.pre r
    obtain ⟨S,b,c,e,rfl,m⟩ :=
      k (y ⊞ old x) g (by rw [A.bun_plus,f,u]; exact d.reg.visible)
    obtain ⟨i,q,ma⟩ := ((b.fixes_host x).and (b.mark x a)).exists
    have t := (ps b i).display y (old x) .bot (tag a) c
      (by rw [S.bot,mark e,u,f,m]; exact d)
    rw [bot,ma] at t
    simp only [Back.tgt,pull_bun,pull_mark,rename_plus,q] at t
    exact ⟨_,_,Set.mem_range_self _,t⟩
  · rintro x _ ⟨a,rfl⟩ r
    obtain ⟨A,y,u,f,k⟩ := adjoin h r.bundle_post
    obtain ⟨g,d⟩ := Display.post r
    obtain ⟨S,b,c,e,rfl,m⟩ :=
      k (old x ⊞ y) g (by rw [A.bun_plus,f,u]; exact d.reg.visible)
    obtain ⟨i,q,ma⟩ := ((b.fixes_host x).and (b.mark x a)).exists
    have t := (ps b i).display (old x) y (tag a) .top c
      (by rw [S.top,Anchors.top,Anchors.host,mark e,u,f,m]; exact d)
    rw [Page.top,ma] at t
    simp only [Back.tgt,pull_bun,pull_top,pull_mark,rename_plus,q] at t
    exact ⟨_,_,Set.mem_range_self _,t⟩

public theorem hull : R.A.Hull R.colors where
  le := by rintro _ _ ⟨a,rfl⟩; exact R.le ..
  top x := ⟨.top,R.top x⟩
  bot x := ⟨.bot,R.bot x⟩
  sup := sup h
  inf := inf h
  map f := map h f
  right m y := right h y m
  closed := closed h
  dense := dense h
  framed := framed h
  opt := opt h

end OAI.NumberTheory.BSD.RADCOM.Coh.Ink.Page.Rich
