module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Ledger

/-!
# The region of continuity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Section Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

open _root_.Filter _root_.Topology

variable {i : Bool}

def Full (x : Shelf F i) := x ∈ closure (Set.range Trayful.notes)

theorem Trayful.full (x : Trayful F i) : Full x.notes := subset_closure ⟨x,rfl⟩

theorem Full.post [F.Sound] [BasicAPI] [AxisAPI] (a : F.Affine)
    {x : Shelf F i} {y : Shelf F (!i)} (hx : Full x) (hy : Full y) :
    Rich (post x y) := by
  refine map_mem_closure (x := (x,y)) (s := Set.range Trayful.notes ×ˢ Set.range Trayful.notes)
    continuous_post ?_ ?_
  · rw [closure_prod_eq]
    exact ⟨hx,hy⟩
  · rintro ⟨_,_⟩ ⟨⟨X,rfl⟩,⟨Y,rfl⟩⟩
    exact ⟨(fill X Y).m,(fill X Y).coin a,by simpa using (fill X Y).cash_eq i⟩

theorem full_limit {α : Type*} {l : Filter α} [l.NeBot] {f : α → Shelf F i} {x}
    (h : Tendsto f l (𝓝 x)) (g : ∀ᶠ a in l, Full (f a)) : Full x :=
  isClosed_closure.mem_of_tendsto h g

variable {ι : Type} [Fintype ι] [Scene F] [Gates F]
  {C : Cart F} [Fintype B.Bad] [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI]
  [Scope.RoomAPI]

theorem Cloth.tendsto_bill (a : C.Meter) {x : Cloth G C.Ext ι} (b : x.Backed B)
    {α : Type*} {l : Filter α} [l.NeBot] {f : α → Shelf F i} {g : α → Shelf F (!i)} {v u}
    (h : Tendsto f l (𝓝 v)) (k : Tendsto g l (𝓝 u))
    (hf : ∀ᶠ j in l, Full (f j)) (hg : ∀ᶠ j in l, Full (g j)) :
    Tendsto (fun j => x.bill C (post (f j) (g j))) l (𝓝 (x.bill C (post v u))) :=
  a.tendsto b.2.1 (Full.post a.affine (full_limit h hf) (full_limit k hg))
    (hf.mp (hg.mono fun _ y z => z.post a.affine y)) tendsto_const_nhds
    ((continuous_post.tendsto _).comp (h.prodMk_nhds k))

end Descent
end OAI.NumberTheory.Langlands.BlochKato
